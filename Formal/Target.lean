module

public import Selection
public import Strict
public import Tree
public import SharpTransfer
public import CompactCut

@[expose] public section


open MeasureTheory Set Distributed2Coloring
open scoped unitInterval
noncomputable section
namespace Colouring
open Colouring.Tree Continuum

/-- Root constraints. -/
def Parameters (x k : ℝ) : Prop :=
  0 < x ∧ x^3+3*x = 1 ∧ 0.2546266 < k ∧ k < 0.2546267 ∧
  (4-6*x^2)*k^3-9*k^2+6*k-1 = 0

def P (k : ℝ) := 1/4 - k*(1-k)^2/16

theorem gamma_eq : gammaT = (2+3*r^2)/384 := by
  unfold gammaT
  field_simp
  linarith only [r_eq,congrArg (r * ·) r_eq]

theorem gamma_bounds : 0.006019297417 < gammaT ∧ gammaT < 0.006019297418 := by
  constructor <;> linarith [coeff_eq, coeff_bounds.1, coeff_bounds.2]

theorem parameters : Parameters r u := by
  refine ⟨by linarith [r_bounds.1], r_eq, by linarith [u_bounds.1],
    by linarith [u_bounds.2], ?_⟩
  have he := u_contact
  rw [gamma_eq] at he
  linarith

theorem parameters_unique {x k : ℝ} (h : Parameters x k) : x = r ∧ k = u := by
  obtain ⟨_,hx,hl,hr,hk⟩ := h
  have hxr := r_unique hx
  subst x
  refine ⟨rfl,u_unique ⟨hl.le,hr.le⟩ ?_⟩
  unfold cubic
  rw [coeff_eq,gamma_eq]
  linarith

theorem candidate_feasible {x k : ℝ} (h : Parameters x k) : P k ∈ uniformScores := by
  rw [(parameters_unique h).2, P, ← treeValue_eq]
  exact ⟨treeRule, treeRule_meas.nullMeasurable, tree_agreement.symm⟩

theorem unrestricted_bounds {x k : ℝ} (h : Parameters x k) :
    ENNReal.ofReal ((13/54:ℝ) + 1/10^63) ≤ ClassicalAlgorithm.pStar ∧
    ClassicalAlgorithm.pStar ≤ ENNReal.ofReal (P k) := by
  rw [(parameters_unique h).2, P, ← treeValue_eq]
  exact ⟨Strict.flin_margin,flin_tree_upper_bound⟩

/-- The outstanding scientific target. This is a proposition, not a proof. -/
def Exact : Prop := ∀ x k, Parameters x k → IsLeast uniformScores (P k)

theorem exact_consequences (h : Exact) {x k : ℝ} (hp : Parameters x k) :
    completedIidOptimum (volume : Measure I) = P k ∧
    ClassicalAlgorithm.pStar = ENNReal.ofReal (P k) := by
  have he : completedIidOptimum (volume : Measure I) = P k := (h x k hp).csInf_eq
  exact ⟨he,by rw [flin_optimum,he]⟩

/-- The remaining lower bound can use exactly one selected optimizer. -/
theorem exact_iff_selected :
    Exact ↔ ∀ g : Continuum.Rule, Measurable g → Alternating g →
      IsLeast uniformScores (agreement volume g) →
      (∀ f, admissible f → agreement volume f = agreement volume g → mean g ≤ mean f) →
      treeValue ≤ agreement volume g := by
  constructor
  · intro h g _ _ hl _
    rw [treeValue_eq]
    exact (h r u parameters).2 hl.1
  · intro h x k hp
    obtain ⟨g,hg,ha,hl,hm⟩ := attainment
    refine ⟨candidate_feasible hp,?_⟩
    rw [(parameters_unique hp).2, P, ← treeValue_eq]
    intro p hmem
    exact (h g hg ha hl hm).trans (hl.2 hmem)

/-- FINAL algebra after B02 and the coefficient identification F12/F14.
The cubic is strictly increasing throughout the larger B01 bracket. -/
theorem exact_of_binary {γ k : ℝ}
    (hB : completedIidOptimum (volume : Measure I) = Sharp.binary γ k)
    (hl : 0.25462 < k) (hh : k < 0.256)
    (he : (8-768*γ)*k^3 - 9*k^2 + 6*k - 1 = 0)
    (hg : γ = gammaT) : Exact := by
  rw [Sharp.stationary_binary he] at hB
  subst γ
  have h0 : 0 < 8-768*gammaT := by linarith [gamma_bounds.2]
  have h1 : 0 < (8-768*gammaT)*(k^2+k*u+u^2) - 9*(k+u) + 6 := by
    have hu : 0 < u := by linarith [u_bounds.1]
    have hk : 0 < k := by linarith
    linarith [mul_nonneg h0.le (show 0 ≤ k^2+k*u+u^2 by positivity),u_bounds.2]
  have hk : k = u := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (k-u)*((8-768*gammaT)*(k^2+k*u+u^2) - 9*(k+u) + 6) = 0 by
      linarith only [he,u_contact])).resolve_right h1.ne')
  apply exact_iff_selected.mpr
  intro g _ _ hs _
  have hx : completedIidOptimum (volume : Measure I) = agreement volume g := hs.csInf_eq
  rw [← hx,hB,hk,treeValue_eq]

end Colouring
#print axioms Colouring.unrestricted_bounds
#print axioms Colouring.parameters_unique
#print axioms Colouring.exact_of_binary
