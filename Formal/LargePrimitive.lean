module

public import SharpLargeData

@[expose] public section


/-! A12. Exact baseline integral in original units on an arbitrary subinterval. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Hessian Strip Colouring.Tree
open Collapse (Bounded bbits)
variable {f g h : Rule} {e X s m l i y z : I} {r w x : I}

def prim (f g : Rule) (x : ℝ) :=
  (1-2*t g)*(x-t g)^3/3 - (q g-t g)*(x-edge g)^3/3 -
    ((q g-t g)*u g-area f)*(x-edge g)^2/2

lemma baseline_int (f g : Rule) : Integrable (baseline f g) volume :=
  (show Continuous (baseline f g) from by unfold baseline; fun_prop).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma interval_primitive {F G : ℝ → ℝ} (hd : ∀ x, HasDerivAt F (G x) x)
    (hc : Continuous G) {d r : I} (h : d ≤ r) :
    (∫ x in Ioo d r, G x) = F r - F d := by
  have hs : Icc (0:ℝ) 1 ∩ Ioo (d:ℝ) (r:ℝ) = Ioo (d:ℝ) (r:ℝ) :=
    inter_eq_right.mpr (fun _ hx => ⟨d.2.1.trans hx.1.le,hx.2.le.trans r.2.2⟩)
  rw [← integral_indicator measurableSet_Ioo]
  change (∫ x : I, (Ioo (d:ℝ) (r:ℝ)).indicator G x) = _
  rw [integral_subtype measurableSet_Icc,setIntegral_indicator measurableSet_Ioo,hs,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (show (d:ℝ) ≤ r from h)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _)

lemma baseline_integral (f g : Rule) {d r : I} (h : d ≤ r) :
    (∫ x in Ioo d r, baseline f g x) = prim f g r - prim f g d := by
  let G := fun x : ℝ => (1-2*t g)*(x-t g)^2 - (x-edge g)*((q g-t g)*(x-q g)-area f)
  refine interval_primitive (G:=G) (F:=prim f g) ?_ (by unfold G; fun_prop) h
  intro x
  have ht := (hasDerivAt_id' x).sub_const (t g)
  have he := (hasDerivAt_id' x).sub_const (edge g:ℝ)
  convert ((((ht.pow 3).const_mul (1-2*t g)).div_const 3).sub
    (((he.pow 3).const_mul (q g-t g)).div_const 3)).sub
      (((he.pow 2).const_mul ((q g-t g)*u g-area f)).div_const 2) using 1
  · funext y
    simp [prim]
  simp only [G,edge,unitInterval.coe_symm_eq,ZPlateau.u,t,q]
  ring

#print axioms baseline_integral
end Colouring.Continuum.Large
