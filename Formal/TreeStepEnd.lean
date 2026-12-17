module

public import TreeStepTail

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip
open Hessian (W N D W_true W_false)
open WeightedLayer (Guard Stable plateauRank plateauLength TerminalData)
open Collapse (Bounded bbits)
open Colouring.Tree (weight)
variable {f:Rule} {r x y : I}

open Mark (nextW)
open Lift (mass_upper)
variable {S T₁ T₂:Set I} {k:ℝ}

abbrev kept (f:Rule) (z:I) := Ioo (endT f) z
abbrev high (f:Rule) (z:I) := Ioo (top f) z
abbrev mid (f:Rule) := kept f (top f)
variable {z:I}


structure Delete (f:Rule) (r z:I) : Prop where
  pins : Pins f r
  ready : Swap.Ready f r
  large : top f≤z
  len : 1-(z:ℝ)=span f r

namespace Delete
variable (d:Delete f r z)
include d
lemma start_lt : endT f<start f := d.pins.order.trans_le d.ready.fit.left
lemma low : endT f<top f := d.start_lt.trans d.ready.order
lemma mass_cut : volume.real (cut f)=floor f := mass_upper _
lemma mass_mid : volume.real (mid f)=floor f-plateauLength (flipOuter f) := by
  rw [massIoo d.low.le]
  change (top f:ℝ)-t f=(1-t f)-(1-(top f:ℝ))
  ring
lemma mass_high : volume.real (high f z)=rem f r := by
  rw [massIoo d.large]
  change (z:ℝ)-(top f:ℝ) = 1-(top f:ℝ)-span f r
  rw [←d.len];ring
lemma mass_kept : volume.real (kept f z)=stop f r := by
  rw [massIoo (d.low.le.trans d.large)]
  change (z:ℝ)-t f=1-t f-span f r
  rw [←d.len];ring
lemma stop_nn : 0≤Step.stop f r := d.mass_kept ▸ measureReal_nonneg
lemma rem_nn : 0≤rem f r := d.mass_high ▸ measureReal_nonneg

lemma high_in :
    ∀ᵐ p:Pair,top f<p.2 → Mark.prev (rev f) (cut f) p=priceTail f p.1 := by
  filter_upwards [ae_before d.ready.bitR] with p hp h
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hp] with i hi
  by_cases he:p.1<upperTrace f i
  · rw [indicator_of_notMem (show p.1∉Ici (upperTrace f i) from he.not_ge),W_false]
    simp [rev,(hi h).mpr he]
  rw [indicator_of_mem (show p.1∈Ici (upperTrace f i) from le_of_not_gt he),Pi.one_apply,W_true]
  have hv:f (i,p.1,p.2)≠true:=fun hh=>he ((hi h).mp hh)
  simpa [rev] using hv

lemma high_out {p:Pair} (hy:top f<p.2) (hx:p.1<1) :
    floor f-plateauLength (flipOuter f)≤nextW (rev f) (cut f) p := by
  have he: (∫ i in mid f,W (rev f) p.1 p.2 i)=volume.real (mid f) := by
    conv_rhs => rw [←mul_one (volume.real _),←smul_eq_mul,←setIntegral_const]
    apply setIntegral_congr_ae measurableSet_Ioo
    filter_upwards [d.ready.fit.band] with i hi ht
    apply W_true
    have hh:f (p.1,p.2,i)≠true:=fun h=>hy.not_ge (((threshold_of_bit (flipOuter_alt d.ready.fit.alt)
      (show flipOuter f (i,p.2,p.1)=true from h)).trans
      (threshold_le_upperTrace _ _ hx)).trans_eq (hi ht))
    simpa [rev] using hh
  rw [←d.mass_mid,←he]
  exact setIntegral_mono_set (out_int (rev_meas d.ready.fit.meas) p).integrableOn
    (Eventually.of_forall fun _=>(bits_bounds _ _).1) (Eventually.of_forall fun _ h=>h.1)

lemma prev_split (p:Pair) :
    Mark.prev (rev f) (cut f) p=
    Mark.prev (rev f) (kept f z) p+Mark.prev (rev f) (Ioi z) p :=
  WeightedLayer.split_tail (in_int (rev_meas d.ready.fit.meas) p) (d.low.le.trans d.large)

lemma empty_extra :
    ∀ᵐ p:Pair,p.1<1→endT f<p.2→(p.1<top f ∨ top f<p.2)→Mark.prev (rev f) (Ioi z) p=0 := by
  filter_upwards [ae_before d.ready.bitL,measurePreserving_snd.quasiMeasurePreserving.ae
    ((d.ready.fit.band.and d.ready.fit.full).and (volume.ae_ne (top f)))]
      with p hp ⟨⟨hl,hu⟩,hn⟩ hx hy ht
  have he:p.1<upperTrace (flipOuter f) p.2 := by
    rcases lt_or_gt_of_ne hn with h|h
    · exact (ht.resolve_right h.not_gt).trans_eq (hl ⟨hy,h⟩).symm
    exact hx.trans_eq (hu h).symm
  apply integral_eq_zero_of_ae
  rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [hp] with i hi hz
  apply W_false
  simp [rev,(hi (d.large.trans_lt hz)).mpr he]

end Delete
#print axioms Delete.high_out
#print axioms Delete.empty_extra

end Colouring.Continuum.Residual.Arms.Step

