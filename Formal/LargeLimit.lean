module

public import LargeWindow

@[expose] public section


/-! A12. The trace is the left limit of actual directed scores
with the exterior collisions included. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Hessian Strip
open Colouring.Tree (both)
open Collapse (Bounded bbits)
variable {f g h : Rule} {e X s m l i y z : I} {r w x : I}

open scoped Topology
open ShellLimit
variable {v : ℕ → I} {d : I} {A : ℕ → Pair → ℝ} {B : Pair → ℝ}


lemma unit_omission (g : Rule) (z : T) : |U g z| ≤ 1 := by
  rw [abs_of_nonneg (U_nn g z)]
  exact sub_le_self _ (bits_bounds g z).1

lemma omit_bound {F : I → ℝ} (hf : ∀ i, |F i| ≤ 1) (d w : I) :
    |∫ i in Ioo d w, F i| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (integrable_const 1) (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hf x))).trans
  rw [setIntegral_const,smul_eq_mul,mul_one]
  exact measureReal_le_one

theorem limit_actual (hg : Measurable g) (ha : Alternating g) (c : Approach v (σ l)) :
    Tendsto (fun n => actual g (v n)) atTop (𝓝 (trace g l)) := by
  let R := Ioo (small g) (σ l)
  have bf : Conv (R ×ˢ R) (fun n => fst₃ g (v n)) (incomingTrace g l) := by
    refine ⟨fun n => fst_bd hg _,⟨1,fun _ _ => unit_omission _ _⟩,?_⟩
    filter_upwards with p _
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [prior_limit ha c.below c.tends p.1 p.2] with n hn
    simp only [fst₃,U,hn,sub_sub_cancel]
  have bc : Conv (R ×ˢ R) (fun n => mid₃ g (v n)) (centralTrace g l) := by
    refine ⟨fun n => mid_bd' hg _,⟨1,fun _ _ => unit_omission _ _⟩,?_⟩
    filter_upwards with p _
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [middle_limit ha c.below c.tends p.1 p.2] with n hn
    simp only [mid₃,U,hn,sub_sub_cancel]
  have be : Conv (R ×ˢ R) (fun n => end₃ g (v n)) (outgoingTrace g l) := by
    refine ⟨fun n => end_bd hg _,⟨1,fun _ _ => unit_omission _ _⟩,?_⟩
    filter_upwards with p _
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [incident_limit ha c.below c.tends p.1 p.2] with n hn
    simp only [end₃,U,hn,sub_sub_cancel]
  have bo : Conv (R ×ˢ R) (fun n => forward g (v n)) (forward g (σ l)) := by
    refine ⟨fun _ => forward_bd hg _,⟨1,fun n p => omit_bound
      (F:=fun z => U g (p.1,p.2,z)) (fun _ => unit_omission _ _) _ _⟩,?_⟩
    filter_upwards with p _
    exact c.moving (Conv.fixed R ((U_bd hg).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))))
  have bi : Conv (R ×ˢ R) (fun n => backward g (v n)) (backward g (σ l)) := by
    refine ⟨fun _ => backward_bd hg _,⟨1,fun n p => omit_bound
      (F:=fun z => U g (z,p.1,p.2)) (fun _ => unit_omission _ _) _ _⟩,?_⟩
    filter_upwards with p _
    exact c.moving (Conv.fixed R ((U_bd hg).comp (measurable_id.prodMk measurable_const)))
  let bv := Conv.const R (1-2*t g)
  have h₁ := (c.moving (c.row_lim bc)).const_mul (1-2*t g)
  have h₂ := c.moving (((bv.sub (c.col_lim bc)).mul (c.row_lim bf)).sub (c.row_lim (bf.mul bo)))
  have h₃ := c.moving (((bv.sub (c.row_lim bc)).mul (c.col_lim be)).sub (c.col_lim (be.mul bi)))
  exact (h₁.add h₂).add h₃

#print axioms limit_actual
end Colouring.Continuum.Large
