module

public import StrictHingeSide

@[expose] public section


/-! W05. Exact first and second interfaces, including the strict tie convention. -/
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

open Mark
variable (d:Regime g h l)
include a b c d
theorem A : ∀ᵐ v:T,v.1∈J g l → v.2.1∈J g l → v.2.2∈Strip.band g →
    (h v=true ↔ inDeg g (v.1,v.2.1)≤l) := by
  filter_upwards [strict_block a b c,at_first (hinge_in a b c d),
    measurePreserving_snd.quasiMeasurePreserving.ae (pins a b c).through]
    with v hv hh hw hx hy hz
  rw [hv hx (.inl hy) (.inr hz),hw (a.term.sel.orient.trans_lt hy.1) hz]
  obtain ⟨hl,hu⟩ := outX_bounds g c.blocks.meas a.term.sel v.2
  rcases hh hx hy with ⟨hn,ht⟩|⟨hn,ht⟩
  · have hc := c.pos
    change 0<1-(l:ℝ)-(1-t g) at hc
    unfold Large.gap at hu
    exact iff_of_true (by linarith only [hn,hu,hc]) ht
  exact iff_of_false (by linarith only [hn,hl]) ht

theorem B : ∀ᵐ v:T,v.1∈J g l → v.2.1∈Strip.band g → v.2.2∈Strip.band g →
    (h v=true ↔ v.1∈leftSet g l) := by
  filter_upwards [strict_block a b c,B_one_of a b c d.phase.toBorder,at_first (ae_before (run_in a c d)),
    at_first (strip_pairs a b c).2.2.2.1,measurePreserving_snd.quasiMeasurePreserving.ae (pins a b c).through]
    with v hv hb hf hh hw hx hy hz
  refine ⟨?_,fun h => hb h hy hz⟩
  intro hn
  by_contra ht
  have he := (hv hx (.inr hy) (.inr hz)).mp hn
  rw [hw hy.1 hz,hh hx hy] at he
  have hm : cRank g l ≤ ∫ x in J g l,Hessian.W h x v.1 v.2.1 := by
    have hu : (∫ _ in initial g l,(1:ℝ)) ≤ ∫ x in initial g l,Hessian.W h x v.1 v.2.1 :=
      setIntegral_mono_on_ae (integrable_const _) ((Collapse.bbits c.blocks.meas).comp
        (measurable_id.prodMk measurable_const)).int.integrableOn (H_meas ..)
        (hf.mono fun _ hx' h' => (Hessian.W_true (hx' h' ⟨hx,ht⟩ (.inr hy))).ge)
    rw [initial,setIntegral_const,smul_eq_mul,mul_one,H_mass d.phase.pos.le d.phase.size] at hu
    exact hu.trans (setIntegral_mono_set ((Collapse.bbits c.blocks.meas).comp
      (measurable_id.prodMk measurable_const)).int.integrableOn
      (Eventually.of_forall fun _ => (bits_bounds _ _).1) (Eventually.of_forall fun _ h => h.1))
  rw [cRank,Mark.height_gap] at hm
  linarith only [he,hm,(outX_bounds g c.blocks.meas a.term.sel v.2).1]

omit b d in
theorem V_zero : ∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l → outDeg g v≤l → outX g h v=0 := by
  filter_upwards [ae_after c.blocks.residual] with v hv hx hy hh
  apply integral_eq_zero_of_ae
  rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hv] with z hz h'
  apply Hessian.W_false
  have hi := h'.2.trans (child_gap a c.blocks).1
  rw [hz hx.2 hy.2 hi]
  exact cut_high a.flat.alt hh hi

theorem A_mass : ∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l →
    outX g h v=Large.gap g*incomingTrace g l v := by
  filter_upwards [ae_after (A a b c d)] with v hv hx hy
  rw [Large.gap,←band_mass a.term.sel,←smul_eq_mul,←setIntegral_const]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [hv] with z hz h'
  by_cases hh:inDeg g v≤l
  · simpa only [incomingTrace,indicator_of_mem (show v∈{p|inDeg g p≤l} from hh),Pi.one_apply]
      using Hessian.W_true ((hz hx hy h').mpr hh)
  simpa only [incomingTrace,indicator_of_notMem (show v∉{p|inDeg g p≤l} from hh)]
    using Hessian.W_false (mt (hz hx hy h').mp hh)

#print axioms A
#print axioms B
#print axioms V_zero
#print axioms A_mass


end Colouring.Continuum.Residual.Arms
