module

public import StrictEulerOverlap

@[expose] public section


/-! R10. Both directional deficits have the same maximum, as required for their product bound. -/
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


include a b c
lemma left_range : ∀ᵐ y:I, y∈leftSet g l → leftCost g l y∈Icc 0 (K₀ g l) := by
  filter_upwards [left_arm a b c] with y hy hx
  refine ⟨sub_nonneg.mpr (i_rows a.flat.meas a.flat.alt hx.1.2),?_⟩
  have he := (hy hx).2
  rw [leftCost,K₀,Euler.rawK,β,height_id]
  linarith only [he]

lemma right_range : ∀ᵐ x:I,x∈rightSet g l → rightCost g l x∈Icc 0 (K₀ g l) := by
  filter_upwards [right_arm a b c] with x hx hy
  refine ⟨sub_nonneg.mpr (k_rows a.flat.meas a.flat.alt hy.1.2),?_⟩
  rw [rightCost,K₀,Euler.rawK,α,height_id]
  linarith only [(hx hy).2]

lemma size_A : A₀ g l ≤ β g l*K₀ g l := by
  have he : A₀ g l ≤ ∫ _ in leftSet g l,K₀ g l :=
    setIntegral_mono_on_ae (left_bd a.flat.meas l).int.integrableOn (integrable_const _)
      (H_meas _ _ _) ((left_range a b c).mono fun _ hz h => (hz h).2)
  rwa [setIntegral_const,smul_eq_mul,H_mass (β_pos a c).le (β_cap _ _)] at he

lemma size_B : B₀ g l ≤ α g l*K₀ g l := by
  have he : B₀ g l ≤ ∫ _ in rightSet g l,K₀ g l :=
    setIntegral_mono_on_ae (right_bd a.flat.meas l).int.integrableOn (integrable_const _)
      (H_meas _ _ _) ((right_range a b c).mono fun _ hz h => (hz h).2)
  rwa [setIntegral_const,smul_eq_mul,H_mass (α_pos c).le (α_cap _ _)] at he

lemma overlap_le (hx:x∈rightSet g l) :
    overlap g l x≤A₀ g l ∧ overlap g l x≤(β g l-M g l x)*K₀ g l := by
  have hi : Bounded (fun y:I => centralTrace g l (x,y)) :=
    (central_bd a.flat.meas l).comp (measurable_const.prodMk measurable_id)
  constructor
  · refine setIntegral_mono_on_ae ((hi.mul (left_bd a.flat.meas l)).int.integrableOn)
      (left_bd a.flat.meas l).int.integrableOn (H_meas _ _ _) ?_
    filter_upwards [left_range a b c] with y hy hz
    exact mul_le_of_le_one_left (hy hz).1 (ind_box _ _).2
  rw [← mass_row a c hx.1,← integral_mul_const]
  refine setIntegral_mono_on_ae ((hi.mul (left_bd a.flat.meas l)).int.integrableOn)
    (hi.int.mul_const _).integrableOn (H_meas _ _ _) ?_
  filter_upwards [left_range a b c] with y hy hz
  exact mul_le_mul_of_nonneg_left (hy hz).2 (ind_box _ _).1

omit b in
lemma K_pos : 0<K₀ g l := by
  unfold K₀ Euler.rawK
  linarith only [c.total,c.pos,show 0≤Large.gap g from sub_nonneg.mpr a.term.sel.orient]

#print axioms overlap_le


end Colouring.Continuum.Residual.Arms
