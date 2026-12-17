module

public import StrictEulerDCT

@[expose] public section


/-! R10. Exact pair masses on the open residual, before any passage to a trace limit. -/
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


open ResetData
open Collapse (bbits)
structure PairData (g h: Rule) (l:I) (v:Pair) : Prop where
  inc_small : inc h v.1 v.2 ≤ᵐ[volume] Ioi (lowerCut g)
  out_small : outSet h v.1 v.2 ≤ᵐ[volume] Ioi (small g)
  inc_mass : volume.real (inc h v.1 v.2 ∩ J g l)=Strip.L g l-inMiss g l v.1 v.2
  out_mass : volume.real (outSet h v.1 v.2 ∩ J g l)=Strip.L g l-outMiss g l v.1 v.2
  inc_eq : N h v.1 v.2=1-q g-inMiss g l v.1 v.2
  out_lower : 1-q g-outMiss g l v.1 v.2 ≤ D h v.1 v.2
  out_upper : D h v.1 v.2 ≤ 1-t g-outMiss g l v.1 v.2

lemma mass_identity {A:Set I} {V:I→ℝ} (hi:Integrable V volume) (ha:MeasurableSet A)
    (hj:lowerCut g ≤ σ l) (he:∀ᵐ z:I, z∈J g l → (A.indicator (1:I→ℝ) z)=V z) :
    volume.real (A∩J g l)=Strip.L g l-(∫ z in J g l,1-V z) := by
  have hc : volume.real (A∩J g l) = ∫ z in J g l,V z := by
    rw [← setIntegral_congr_ae measurableSet_Ioo he,integral_indicator_one ha,
      measureReal_def,measureReal_def,Measure.restrict_apply ha]
  rw [hc,integral_sub (integrable_const _) hi.integrableOn,setIntegral_const,smul_eq_mul,
    mul_one,massIoo hj]
  unfold Strip.L q
  ring

include a b c
theorem pair_data : ∀ᵐ v:Pair, v.1∈J g l → v.2∈J g l → PairData g h l v := by
  have hj := (child_gap a c.blocks).1.le
  filter_upwards [ae_before (Pins.outer a b c),ae_after (Pins.outer a b c),
    ae_before c.blocks.residual,ae_after c.blocks.residual,ae_after (c.blocks.earlier a),
    c.blocks.outgoing_bound a,c.blocks.incoming_floor a] with v hv hv' h₁ h₂ h₃ hd hn hx hy
  have hi : inc h v.1 v.2 ≤ᵐ[volume] Ioi (lowerCut g) := by
    filter_upwards [hv,volume.ae_ne (lowerCut g)] with z hz hn h
    exact lt_of_le_of_ne (α := I) (le_of_not_gt fun h' => hz.stop h' hx.1 h) hn.symm
  have ho : outSet h v.1 v.2 ≤ᵐ[volume] Ioi (small g) := by
    filter_upwards [hv',volume.ae_ne (small g)] with z hz hn h
    exact lt_of_le_of_ne (α := I) (le_of_not_gt fun h' => hz.last (a.term.sel.orient.trans_lt hy.1) h' h) hn.symm
  have hu : ∀ᵐ z:I, z∈J g l → bits h (z,v.1,v.2)=bits g (z,v.1,v.2) := by
    filter_upwards [h₁] with z hz h
    simp [bits,event,indicator,hz h.2 hx.2 hy.2]
  have hw : ∀ᵐ z:I, z∈J g l → bits h (v.1,v.2,z)=bits g (v.1,v.2,z) := by
    filter_upwards [h₂] with z hz h
    cases hg : g (v.1,v.2,z) <;> simp [bits,event,indicator,hz hx.2 hy.2 h.2,hg]
  refine ⟨hi,ho,mass_identity ((bbits a.flat.meas).comp (measurable_id.prodMk measurable_const)).int
    (inc_meas c.blocks.meas v.1 v.2) hj hu,
    mass_identity ((bbits a.flat.meas).comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))).int (out_meas c.blocks.meas v.1 v.2) hj hw,?_,?_,
    (hd hx hy).1⟩
  · refine le_antisymm ?_ (hn hx hy)
    rw [show N h v.1 v.2 = ∫ w, bits h (w,v.1,v.2) from (Collapse.int_in c.blocks.meas v).symm]
    apply out_ceiling ((bbits c.blocks.meas).comp (measurable_id.prodMk measurable_const))
      ((bbits a.flat.meas).comp (measurable_id.prodMk measurable_const))
      (fun _ => (bits_bounds _ _).2) le_rfl
    filter_upwards [hu,hv] with z hz hz'
    exact ⟨hz,fun h => Hessian.W_false (hz'.stop h hx.1)⟩
  rw [show D h v.1 v.2 = ∫ w, bits h (v.1,v.2,w) from (Collapse.int_out c.blocks.meas v).symm]
  apply in_floor ((bbits c.blocks.meas).comp (measurable_const.prodMk
    (measurable_const.prodMk measurable_id))) ((bbits a.flat.meas).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    (fun _ => (bits_bounds _ _).1) hj
  filter_upwards [hw,h₃] with z hz hz'
  exact ⟨hz,fun h => Hessian.W_true (hz' hx.1 hy.1 (hy.2.trans h) h)⟩

#print axioms pair_data


end Colouring.Continuum.Residual.Arms
