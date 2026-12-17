module

public import StrictOneFlatInitial
public import TreeLargeArea

@[expose] public section


/-! A13. Normalize the actual terminal representative by the remaining
gap. The numerical input follows from the verified explicit tree. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau

variable {f g : Rule} {e X s m : I} (a : Endpoint f g e X s m)
    (b : FlatLow f (lowerCut (flipOuter f))) (hd : 0.08 < q f-t f)

lemma sharper : 0.035366 < Sharp.κ₀ := by
  unfold Sharp.κ₀
  linarith only [Tree.tree_upper_bound,Tree.treeValue_bounds.2]

include a b hd
theorem norm_inputs : Scalar.Inputs (1/u f) ((q f-t f)/u f) (t f/u f)
    (area f/(u f)^2) (bCut f/u f) := by
  have v := a.active.proj.budgets a.active.sel
  have hp := v.up
  have hu := Sharp.product_component hp (add_pos v.tp v.bpo) (sub_pos.mpr v.bq)
    (by linarith only [v.sum]) (v.kv.trans_le v.charge)
  have he : 1 ≤ (t f+bCut f)*3 := by
    refine a.bound.trans (mul_le_mul_of_nonneg_left ?_ (add_pos v.tp v.bpo).le)
    linarith only [s.2.1,mul_nonneg s.2.1 (sub_nonneg.mpr s.2.2)]
  refine ⟨?_,?_,?_,?_,(div_lt_iff₀ hp).mpr a.trim.2.2.2.1,?_,?_,?_,
    div_nonneg v.Ap (sq_nonneg _),div_pos v.bpo hp,?_⟩
  · field_simp
    linarith only [v.sum]
  · exact (lt_div_iff₀ hp).mpr (by linarith only [hu.2])
  · exact (div_lt_iff₀ hp).mpr (by linarith only [hu.1])
  · field_simp
    linarith only [hd]
  · field_simp
    linarith only [a.trim.1]
  · field_simp
    linarith only [he]
  · have hh := sharper
    rw [OneFlat.kappa a b] at hh
    field_simp
    linarith only [hh]
  have hw := OneFlat.effective_width a b
  field_simp at hw ⊢
  linarith only [hw]

theorem actual_guards :
    0.19 ≤ (q g-t g)/u g ∧ (q g-t g)/u g ≤ 0.813 ∧
    area f ≤ (q g-t g)*(u g-(q g-t g)) ∧ area f < (u g-(q g-t g))^2 := by
  rw [a.q_eq,a.t_eq,a.u_eq]
  have c := norm_inputs a b hd
  obtain ⟨h₁,h₂⟩ := Scalar.guard_area c
  have hp := upos a.active.sel
  refine ⟨c.dlow.le,c.ratio.le,?_,?_⟩
  · field_simp at h₁
    linarith only [h₁]
  field_simp at h₂
  linarith only [h₂]

#print axioms norm_inputs
#print axioms actual_guards
end Colouring.Continuum.Large
