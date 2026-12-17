module

public import TreeChildMiddle

@[expose] public section


/-! W03. The two middle positions including strip interactions. -/
open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large Hessian
open Collapse (Bounded)
variable {g h : Rule} {l w : I} {p : Blocks} {r m : ℝ} {ρ : I → I}
  {F : I → ℝ} (a : Board g h l w p r ρ) (b : Shift g l w r F m)

include a b
lemma middle_charge :
    ∀ᵐ v:Pair,F v.1*F v.2*(1-N h v.1 v.2)*D h v.1 v.2 =
      (H g l r ×ˢ H g l r).indicator
        (fun z => (F z.1*(q g+kLength g l z.1))*(F z.2*(1-q g-P₀ g l (ρ z.2)))) v +
      (E₁ l w ×ˢ H g l r).indicator (fun z => F z.1*F z.2) v*((w:ℝ)*(1-t g)) +
      ((univ:Set I) ×ˢ E₁ l w).indicator (fun z => F z.1*F z.2) v * (q g*l) := by
  filter_upwards [middle_low a,middle_cross a,middle_strip a,before_strip a]
    with v hi hc he hn
  by_cases hx : F v.1=0
  · simp [Set.indicator,hx]
  by_cases hy : F v.2=0
  · simp [Set.indicator,hy]
  rcases b.supp _ hy with y|y
  · have hy' : v.2∉E₁ l w := fun h => h.1.not_gt y.1.2
    rcases b.supp _ hx with x|x
    · have hx' : v.1∉E₁ l w := fun h => h.1.not_gt x.1.2
      simp only [Set.indicator,mem_prod,x,y,hx',hy',and_self,ite_true,false_and,and_false,
        ite_false,(hi x y).1,(hi x y).2]
      ring
    have hx' : v.1∉H g l r := fun h => x.1.not_gt h.1.2
    simp only [Set.indicator,mem_prod,x,y,hx',hy',and_self,ite_true,false_and,and_false,
      ite_false,(hc x y.1).1,(hc x y.1).2]
    ring
  have hy' : v.2∉H g l r := fun h => y.1.not_gt h.1.2
  have hu : v.1∈J g l ∪ E₁ l w := (b.supp _ hx).imp (fun h => h.1) id
  simp only [Set.indicator,mem_prod,y,hy',and_false,mem_univ,and_self,ite_false,ite_true,
    he hu y,hn hu y]
  ring

lemma middle_total (hd : Measurable ρ) :
    (∫ v:Pair,F v.1*F v.2*(1-N h v.1 v.2)*D h v.1 v.2) =
      (m*q g+(∫ x in H g l r,F x*kLength g l x))*
        (m*(1-q g)-(∫ x in H g l r,F x*P₀ g l (ρ x))) -
      m^2*w*(1-t g) := by
  have ht := col_bd (outgoing_bd a.sel.meas l) (lowerCut g) (σ l)
  have hp := (P_bd a.sel.meas l).comp hd
  have hi := b.bd.mul ((Bounded.const (q g)).add ht)
  have hj := b.bd.mul ((Bounded.const (1-q g)).sub hp)
  have h₁ := (((hi.comp measurable_fst).mul (hj.comp measurable_snd)).indicator
    ((H_meas g l r).prod (H_meas g l r))).int
  have h₂ := (((b.bd.comp measurable_fst).mul (b.bd.comp measurable_snd)).indicator
    ((show MeasurableSet (E₁ l w) from measurableSet_Ioo).prod (H_meas g l r))).int.mul_const
      ((w:ℝ)*(1-t g))
  have h₃ := (((b.bd.comp measurable_fst).mul (b.bd.comp measurable_snd)).indicator
    (MeasurableSet.univ.prod (show MeasurableSet (E₁ l w) from measurableSet_Ioo))).int.mul_const
      (q g*l)
  have hi' : (∫ x in H g l r,F x*(q g+kLength g l x)) = m*q g+(∫ x in H g l r,F x*kLength g l x) := by
    simp_rw [mul_add]
    erw [integral_add (b.bd.int.mul_const _).integrableOn (b.bd.mul ht).int.integrableOn,
      integral_mul_const,b.total]
  have hj' : (∫ x in H g l r,F x*(1-q g-P₀ g l (ρ x))) = m*(1-q g)-(∫ x in H g l r,F x*P₀ g l (ρ x)) := by
    simp_rw [mul_sub _ (1-q g) (P₀ g l _)]
    erw [integral_sub (b.bd.int.mul_const _).integrableOn (b.bd.mul hp).int.integrableOn,
      integral_mul_const,b.total]
  erw [integral_congr_ae (middle_charge a b),integral_add (h₁.add h₂) h₃,integral_add h₁ h₂,
    integral_mul_const,integral_mul_const,integral_indicator ((H_meas _ _ _).prod (H_meas _ _ _)),
    integral_indicator (measurableSet_Ioo.prod (H_meas _ _ _)),
    integral_indicator (MeasurableSet.univ.prod measurableSet_Ioo),Measure.volume_eq_prod,
    setIntegral_prod_mul (fun x => F x*(q g+kLength g l x)) (fun y => F y*(1-q g-P₀ g l (ρ y))),
    setIntegral_prod_mul F F,setIntegral_prod_mul F F,hi',hj',b.onE,b.total,setIntegral_univ,b.mean]
  ring

#print axioms middle_total
end Colouring.Continuum.Residual.Arms
