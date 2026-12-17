module

public import Bridge
public import TreeConstants

@[expose] public section


/-!
Exact upper bound for the unrestricted one-round problem.
The lengths here are divided by two relative to reports/tree-optimum.md.
This proof establishes attainment of the stated probability, independently
of any conjecture on optimality or structure of minimizers.
-/

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

noncomputable section
namespace Colouring.Tree

/-- The state after the first jump. -/
def start : Stage where
  r := r
  i := u/2
  L := ⟨(1+u)/2, by constructor <;> linarith [u_bounds.1, u_bounds.2]⟩
  hr := by linarith [r_bounds.1]
  hr' := by linarith [r_bounds.2]
  hi := by linarith [u_bounds.1]
  fit := by
    change _ ≤ (1+u)/2
    have H : 2+r-r^2 ≤ 3 := by nlinarith [r_bounds.2]
    linarith [mul_le_mul_of_nonneg_right H (show 0 ≤ u/2 by linarith [u_bounds.1]), u_bounds.2]

def root := jump start.L 1 (flip start.L start.rule)

theorem root_meas : MeasurableSet root :=
  jump_meas _ _ (flip_meas _ start.rule_meas)

theorem root_eval : 1 - 2*M root + 2*J root = treeValue := by
  have ha : start.L ≤ (1:I) := start.L.2.2
  have hs := flip_sub start.L start.rule
  have cost := start.cost
  rw [root, jump_J ha hs, jump_M ha hs, flip_J start.rule_meas start.rule_sub,
    flip_M start.rule_meas start.rule_sub, treeValue, value]
  simp only [show start.i = u/2 from rfl, show start.r = r from rfl,
    show (start.L:ℝ) = (1+u)/2 from rfl, show ((1:I):ℝ) = 1 from rfl] at cost ⊢
  linarith

private theorem quad_pres :
    MeasurePreserving (fun x : Fin 4 → I => (x 0,x 1,x 2,x 3))
      (Measure.pi (fun _ : Fin 4 => (volume : Measure I))) volume := by
  let ν := Measure.pi (fun _ : Fin 4 => (volume : Measure I))
  let e (i : Fin 4) (x : Fin 4 → I) := x i
  have he : iIndepFun e ν :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hs (i) : HasLaw (e i) volume ν :=
    (measurePreserving_eval (fun _ : Fin 4 => (volume : Measure I)) i).hasLaw
  have ha := (he.indepFun (show (0:Fin 4) ≠ 1 by decide)).hasLaw_prod (hs 0) (hs 1)
  have hb := (he.indepFun (show (2:Fin 4) ≠ 3 by decide)).hasLaw_prod (hs 2) (hs 3)
  have hp := (he.indepFun_prodMk_prodMk (fun i => measurable_pi_apply i)
    0 1 2 3 (by decide) (by decide) (by decide) (by decide)).hasLaw_prod ha hb
  exact volume_preserving_prodAssoc.comp (hp.measurePreserving (by fun_prop))

open Classical in
def treeRule (x : Triple) : Bool := if x ∈ root then true else false

theorem treeRule_meas : Measurable treeRule :=
  Measurable.ite root_meas measurable_const measurable_const

/-- Exact probability on four iid uniforms, with the two repeated seeds shared. -/
theorem tree_probability :
    (Measure.pi (fun _ : Fin 4 => (volume : Measure I))).real
      {x | treeRule (x 0,x 1,x 2) = treeRule (x 1,x 2,x 3)} = treeValue := by
  let A : Set Quad := (univ : Set I) ×ˢ root
  let B := rot ⁻¹' A
  have ha : MeasurableSet A := MeasurableSet.univ.prod root_meas
  have hb : MeasurableSet B := ha.preimage rot_pres.measurable
  have hd : Disjoint (A ∪ B)ᶜ (both root) :=
    disjoint_left.2 fun _ h hh => h (Or.inl ⟨mem_univ _,hh.2⟩)
  have hboth : B ∩ A = both root := by
    ext x
    simp [A,B,both,rot]
  have eq : {x : Fin 4 → I | treeRule (x 0,x 1,x 2) = treeRule (x 1,x 2,x 3)} =
      (fun x : Fin 4 → I => (x 0,x 1,x 2,x 3)) ⁻¹' ((A ∪ B)ᶜ ∪ both root) := by
    ext x
    simp [A,B,both,rot,left,treeRule]
    grind
  have hi := measureReal_union_add_inter (μ := volume) (s := B) ha
  have hB : volume.real B = volume.real A :=
    rot_pres.measureReal_preimage ha.nullMeasurableSet
  have hA : volume.real A = M root := by
    rw [show A = (univ : Set I) ×ˢ root from rfl, vprod, probReal_univ, one_mul, M]
  rw [hboth, union_comm, hB, hA] at hi
  rw [eq, quad_pres.measureReal_preimage
    (((ha.union hb).compl.union (both_meas root_meas)).nullMeasurableSet),
    measureReal_union hd (both_meas root_meas), measureReal_compl (ha.union hb), probReal_univ]
  have he := root_eval
  unfold J at he
  linarith

theorem tree_agreement : agreement (volume : Measure I) treeRule = treeValue :=
  (agreement_eq_probability volume treeRule_meas).trans tree_probability

theorem tree_upper_bound : completedIidOptimum (volume : Measure I) ≤ treeValue := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨f,hf,rfl⟩
    exact integral_nonneg (fun _ => by unfold edgeValue; split <;> norm_num)
  · exact ⟨treeRule,treeRule_meas.nullMeasurable,tree_agreement.symm⟩

open Distributed2Coloring

theorem flin_attainment :
    ∃ a : ClassicalAlgorithm, a.p = ENNReal.ofReal treeValue := by
  change ENNReal.ofReal treeValue ∈ Set.range ClassicalAlgorithm.p
  rw [flin_scores]
  exact ⟨treeValue,⟨treeRule,treeRule_meas.nullMeasurable,tree_agreement.symm⟩,rfl⟩

theorem flin_tree_upper_bound : ClassicalAlgorithm.pStar ≤ ENNReal.ofReal treeValue := by
  rw [flin_optimum]
  exact ENNReal.ofReal_le_ofReal tree_upper_bound

end Colouring.Tree

#print axioms Colouring.Tree.tree_probability
#print axioms Colouring.Tree.tree_upper_bound
#print axioms Colouring.Tree.treeValue_bounds
#print axioms Colouring.Tree.flin_attainment
#print axioms Colouring.Tree.flin_tree_upper_bound

namespace Colouring.Tree

/-- Contact coefficient in reports/joint-exact-route.md. -/
noncomputable def gammaT := (1+r)^2 * (r^2-2*r+2) / (384*(1+r^2))

theorem coeff_eq : coeff r = -256 * gammaT := by
  unfold coeff gammaT
  field_simp
  ring

theorem u_contact : (8-768*gammaT)*u^3 - 9*u^2 + 6*u - 1 = 0 := by
  have h := u_eq
  rw [coeff_eq] at h
  linarith

theorem treeValue_eq : treeValue = 1/4 - u*(1-u)^2/16 := by
  unfold treeValue value
  linarith [congrArg (fun x : ℝ => u*x) u_eq]

end Colouring.Tree

#print axioms Colouring.Tree.treeValue_eq
#print axioms Colouring.Tree.u_contact
