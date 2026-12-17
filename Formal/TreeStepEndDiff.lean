module

public import TreeStepEnd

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

variable {z:I}
namespace Delete
variable (d:Delete f r z)
include d

lemma upper_box (p:Pair) :
    box (rev f) (cut f) (stop f r) p≤floor f*stop f r := by
  have hn:=Mark.prev_bounds (rev_meas d.ready.fit.meas) (show MeasurableSet (cut f) from
    measurableSet_Ioi) p
  have hd : 0≤nextW (rev f) (cut f) p:=integral_nonneg fun _=>(bits_bounds _ _).1
  unfold box
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ hd) hn.1).trans
    (mul_le_mul_of_nonneg_right (hn.2.trans_eq d.mass_cut) d.stop_nn)

lemma remain_box (p:Pair) : box (rev f) (cut f) (stop f r) p -
    box (rev f) (kept f z) (stop f r) p ≤ Mark.prev (rev f) (Ioi z) p*stop f r := by
  have hf:=rev_meas d.ready.fit.meas
  have hn:=Mark.prev_bounds hf (show MeasurableSet (kept f z) from measurableSet_Ioo) p
  have he:=Mark.prev_bounds hf (show MeasurableSet (Ioi z) from measurableSet_Ioi) p
  have hd : 0≤nextW (rev f) (cut f) p:=integral_nonneg fun _=>(bits_bounds _ _).1
  have hl : nextW (rev f) (kept f z) p≤nextW (rev f) (cut f) p:=
    setIntegral_mono_set (out_int hf p).integrableOn (Eventually.of_forall fun _=>(bits_bounds _ _).1)
      (Eventually.of_forall fun _ h=>h.1)
  rw [box,box,d.prev_split]
  linarith only [mul_nonneg he.1 hd,mul_le_mul_of_nonneg_left hl hn.1]

lemma high_box {p:Pair} (hy:top f<p.2) (hx:p.1<1)
    (he:Mark.prev (rev f) (cut f) p=priceTail f p.1) :
    box (rev f) (cut f) (stop f r) p ≤ rem f r*priceTail f p.1 := by
  rw [box,he,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (priceTail_nonneg ..)
  have hh:=d.high_out hy hx
  unfold stop rem
  linarith only [hh]

lemma upper_diff :
    ∀ᵐ p:Pair,window (rev f) (cut f) (stop f r) p - window (rev f) (kept f z) (stop f r) p ≤
      tile (high f z) (mid f) (span f r*stop f r) p+
      tile (Ioi z) (mid f) (floor f*stop f r) p+
      line (cut f) (Ioi z) (fun x=>rem f r*priceTail f x) p+
      tile (Ioi z) (high f z) (rem f r*((start f:ℝ)-t f)) p := by
  have hs:0≤ span f r := sub_nonneg.mpr d.pins.state.right.le
  have hf:0≤floor f:=sub_nonneg.mpr (endT f).2.2
  have ht:0≤(start f:ℝ)-t f := sub_nonneg.mpr d.start_lt.le
  have hv : MeasurableSet (Ioi z):=measurableSet_Ioi
  filter_upwards [d.empty_extra,d.high_in,
    measurePreserving_fst.quasiMeasurePreserving.ae (((volume.ae_ne (1:I)).and
      (volume.ae_ne z)).and (volume.ae_ne (top f))),
    measurePreserving_snd.quasiMeasurePreserving.ae ((volume.ae_ne z).and (volume.ae_ne (top f)))]
      with p he hu ⟨⟨hx,hxz⟩,hxm⟩ ⟨hyz,hym⟩
  have h₁:0≤tile (high f z) (mid f) (span f r*stop f r) p :=
    indicator_nonneg (fun _ _=>mul_nonneg hs d.stop_nn) _
  have h₂:0≤tile (Ioi z) (mid f) (floor f*stop f r) p :=
    indicator_nonneg (fun _ _=>mul_nonneg hf d.stop_nn) _
  have h₃:0≤line (cut f) (Ioi z) (fun x=>rem f r*priceTail f x) p :=
    indicator_nonneg (fun _ _=>mul_nonneg d.rem_nn (priceTail_nonneg ..)) _
  have h₄:0≤tile (Ioi z) (high f z) (rem f r*((start f:ℝ)-t f)) p :=
    indicator_nonneg (fun _ _=>mul_nonneg d.rem_nn ht) _
  have h₀:=add_nonneg (add_nonneg (add_nonneg h₁ h₂) h₃) h₄
  have hx':p.1<1:=lt_of_le_of_ne p.1.2.2 hx
  unfold window
  by_cases hp:p∈cut f ×ˢ cut f
  case neg =>
    rw [indicator_of_notMem hp,indicator_of_notMem
      (show p∉kept f z ×ˢ kept f z from fun h=>hp ⟨h.1.1,h.2.1⟩),sub_zero]
    exact h₀
  rw [indicator_of_mem hp]
  by_cases hk:p∈kept f z ×ˢ kept f z
  · rw [indicator_of_mem hk]
    refine (d.remain_box p).trans ?_
    by_cases hw:p.1<top f ∨ top f<p.2
    · rw [he hx' hp.2 hw,zero_mul]
      exact h₀
    push Not at hw
    have hh:p∈high f z ×ˢ mid f := ⟨⟨lt_of_le_of_ne hw.1 hxm.symm,hk.1.2⟩,
      ⟨hp.2,lt_of_le_of_ne hw.2 hym⟩⟩
    refine le_trans ?_ (le_add_of_nonneg_right h₄)
    refine le_trans ?_ (le_add_of_nonneg_right h₃)
    refine le_trans ?_ (le_add_of_nonneg_right h₂)
    rw [tile,indicator_of_mem hh]
    exact mul_le_mul_of_nonneg_right ((Mark.prev_bounds (rev_meas d.ready.fit.meas) hv p).2.trans_eq
      ((mass_upper z).trans d.len)) d.stop_nn
  rw [indicator_of_notMem hk,sub_zero]
  rcases lt_or_gt_of_ne hyz with hy|hy
  · have hxp:z<p.1:=lt_of_le_of_ne (le_of_not_gt (fun h=>hk ⟨⟨hp.1,h⟩,hp.2,hy⟩)) hxz.symm
    rcases lt_or_gt_of_ne hym with hm|hm
    · refine le_trans ?_ (le_add_of_nonneg_right h₄)
      refine le_trans ?_ (le_add_of_nonneg_right h₃)
      refine le_trans ?_ (le_add_of_nonneg_left h₁)
      rw [tile,indicator_of_mem (show p∈Ioi z ×ˢ mid f from ⟨hxp,hp.2,hm⟩)]
      exact d.upper_box p
    refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg (add_nonneg h₁ h₂) h₃))
    rw [tile,indicator_of_mem (show p∈Ioi z ×ˢ high f z from ⟨hxp,hm,hy⟩)]
    exact (d.high_box hm hx' (hu hm)).trans (mul_le_mul_of_nonneg_left
      (pay_bound d.ready d.pins.order hx') d.rem_nn)
  refine le_trans ?_ (le_add_of_nonneg_right h₄)
  refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg h₁ h₂))
  rw [line,indicator_of_mem (show p∈cut f ×ˢ Ioi z from ⟨hp.1,hy⟩)]
  exact d.high_box (d.large.trans_lt hy) hx' (hu (d.large.trans_lt hy))

end Delete
#print axioms Delete.upper_diff

end Colouring.Continuum.Residual.Arms.Step

