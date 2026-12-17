module

public import StrictSupportBorder

@[expose] public section


/-! W02. Strict border widths pin both low interfaces and make the entire central cube vanish. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)


open Hessian (W W_false W_true)
open Mark (outX incoming)
lemma at_first {P:Pair→Prop} (hp:∀ᵐ v:Pair,P v) : ∀ᵐ v:T,P (v.1,v.2.1) :=
  (show MeasurePreserving (fun v:T => (v.1,v.2.1)) volume volume from
    measurePreserving_fst.comp PairStep.outward_mp.symm).quasiMeasurePreserving.ae hp

include a b c
theorem A_zero_of (d:Border g l) :
    ∀ᵐ v:T,v.1∈J g l → v.2.1∈leftSet g l → v.2.2∈Strip.band g → h v≠true := by
  filter_upwards [at_first (Mark.interior a b c),at_first (Mark.low_cells a c d.alpha.le),
    measurePreserving_snd.quasiMeasurePreserving.ae (Mark.pins a b c).through,
    measurePreserving_snd.quasiMeasurePreserving.ae
      (measurePreserving_fst.quasiMeasurePreserving.ae d.left),
    weak_bit c.blocks.meas c.blocks.opt] with v hv hl hd ht he hx hy hz h'
  have hu := he.1 h'
  rw [hv hx hy.1,hd (a.term.sel.orient.trans_lt hy.1.1) hz] at hu
  have hh := ht hy
  rw [Mark.height_gap] at hh
  linarith only [hu,hh,(hl hx hy).1,(Mark.outX_bounds g c.blocks.meas a.term.sel v.2).1]

theorem B_one_of (d:Border g l) :
    ∀ᵐ v:T,v.1∈leftSet g l → v.2.1∈Strip.band g → v.2.2∈Strip.band g → h v=true := by
  filter_upwards [at_first (Mark.strip_pairs a b c).2.2.2.1,at_first (ae_before (A_zero_of a b c d)),
    measurePreserving_snd.quasiMeasurePreserving.ae (c.blocks.out_flat a),
    weak_bit c.blocks.meas c.blocks.opt] with v hv ha hd he hx hy hz
  have hm : (∫ x in J g l,W h x v.1 v.2.1)=0 := by
    apply integral_eq_zero_of_ae
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [ha] with x hh hx'
    exact W_false (hh hx' hx hy)
  by_contra h'
  have hu := he.2 h'
  have hd' := hd hz.1
  rw [OneFlat.end_cut a b] at hd'
  rw [hv hx.1 hy,hm] at hu
  have hp : (l:ℝ)<t g := by
    have hc := c.pos
    change 0<1-(l:ℝ)-(1-t g) at hc
    linarith only [hc]
  change D h v.2.1 v.2.2≤1-t g at hd'
  linarith only [hp,hd',hu]

theorem cube_zero_of (d:Border g l) :
    ∀ᵐ v:T,v.1∈Strip.band g → v.2.1∈Strip.band g → v.2.2∈Strip.band g → h v≠true := by
  filter_upwards [at_first (Mark.strip_pairs a b c).2.2.2.2,at_first (ae_before (B_one_of a b c d)),
    measurePreserving_snd.quasiMeasurePreserving.ae (Mark.pins a b c).through,
    weak_bit c.blocks.meas c.blocks.opt] with v hv hb hd he hx hy hz h'
  have hm : β g l ≤ ∫ x in J g l,W h x v.1 v.2.1 := by
    have h₀ : (∫ x in leftSet g l,W h x v.1 v.2.1) =
        ∫ _ in leftSet g l,(1:ℝ) :=
      setIntegral_congr_ae (H_meas _ _ _) (hb.mono fun _ h h' => W_true (h h' hx hy))
    rw [setIntegral_const,smul_eq_mul,mul_one,H_mass (β_pos a c).le (β_cap _ _)] at h₀
    rw [← h₀]
    exact setIntegral_mono_set ((Collapse.bbits c.blocks.meas).comp
      (measurable_id.prodMk measurable_const)).int.integrableOn
      (Eventually.of_forall fun _ => (bits_bounds _ _).1) (Eventually.of_forall fun _ h => h.1)
  have hu := he.1 h'
  rw [hd hy.1 hz] at hu
  have hh := c.right
  rw [Mark.height_gap] at hh
  have hi : 0≤Mark.inX g h (v.1,v.2.1) := integral_nonneg (fun _ => (bits_bounds _ _).1)
  linarith only [hu,hh,hi,hm,hv hx hy,(Mark.outX_bounds g c.blocks.meas a.term.sel v.2).1]

#print axioms A_zero_of
#print axioms B_one_of
#print axioms cube_zero_of


end Colouring.Continuum.Residual.Arms
