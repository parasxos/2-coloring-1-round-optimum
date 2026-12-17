module

public import TreeChildMiddleBill
public import SharpSupportQuad

@[expose] public section


/-! W03. The reflected Hessian inequality, in the coordinates of the
original optimizer. All normalizing terms and both changes at the last
strip have been included. -/
open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large Hessian
open Collapse (Bounded)
variable {g h : Rule} {l w : I} {p : Blocks} {r m : ℝ} {ρ : I → I}
  {F : I → ℝ} (a : Board g h l w p r ρ) (b : Shift g l w r F m)

include a b
lemma front_total (hd : Measurable ρ) :
    (∫ v:Pair,(F v.1+F v.2)*nB h F v*D h v.1 v.2) =
      (∫ x in H g l r,F x*P₀ g l (ρ x))*(m*(1-t g)) +
      m*Large.gap g*(m*(1-t g)) := by
  have hc : Bounded (fun v:Pair => F v.1*incomingTrace g l (ρ v.1,v.2)) :=
    (b.bd.comp measurable_fst).mul ((incoming_bd a.sel.meas l).comp
      ((hd.comp measurable_fst).prodMk measurable_snd))
  have hi := (hc.indicator ((H_meas g l r).prod (show MeasurableSet (J g l) from measurableSet_Ioo))).int
  have hj := ((b.bd.comp measurable_fst).indicator
    ((H_meas g l r).prod (show MeasurableSet (Strip.band g) from measurableSet_Ioo))).int
  have hv : (∫ v in H g l r ×ˢ Strip.band g,F v.1)=m*Large.gap g := by
    rw [Measure.volume_eq_prod,setIntegral_prod _ (b.bd.comp measurable_fst).int.integrableOn]
    simp_rw [setIntegral_const,smul_eq_mul,band_mass a.sel,integral_const_mul,b.total]
    ring
  have hu : (∫ v in H g l r ×ˢ J g l,F v.1*incomingTrace g l (ρ v.1,v.2))=
      ∫ x in H g l r,F x*P₀ g l (ρ x) := by
    rw [Measure.volume_eq_prod,setIntegral_prod _ hc.int.integrableOn]
    simp_rw [integral_const_mul]
    rfl
  erw [integral_congr_ae (front_charge a b),integral_add (hi.mul_const _) (hj.mul_const _),
    integral_mul_const,integral_mul_const,integral_indicator ((H_meas _ _ _).prod measurableSet_Ioo),
    integral_indicator ((H_meas _ _ _).prod measurableSet_Ioo),hv,hu]

lemma back_total :
    (∫ v:Pair,(F v.1+F v.2)*(1-N h v.1 v.2)*dB h F v) =
      (∫ x in H g l r,F x*kLength g l x)*(m*q g) -
      ((w:ℝ)-q g)*m*(m*q g) := by
  have hc : Bounded (fun v:Pair => F v.2 * outgoingTrace g l v) :=
    (b.bd.comp measurable_snd).mul (outgoing_bd a.sel.meas l)
  have he : MeasurableSet (J g l ∪ E₁ l w) := measurableSet_Ioo.union measurableSet_Ioo
  have hi := (hc.indicator ((show MeasurableSet (J g l) from measurableSet_Ioo).prod
    (H_meas g l r))).int
  have hk : Bounded (fun v:Pair => F v.1+F v.2) :=
    (b.bd.comp measurable_fst).add (b.bd.comp measurable_snd)
  have hj := (hk.indicator (he.prod (show MeasurableSet (E₁ l w) from measurableSet_Ioo))).int
  have hs : Disjoint (J g l) (E₁ l w) := disjoint_left.mpr fun _ h h' => h.2.not_gt h'.1
  have hh : (∫ x in J g l ∪ E₁ l w,F x)=0 := by
    rw [setIntegral_union hs measurableSet_Ioo b.bd.int.integrableOn b.bd.int.integrableOn,
      b.onR,b.onE,add_neg_cancel]
  have hv : (∫ v in (J g l ∪ E₁ l w) ×ˢ E₁ l w,F v.1+F v.2) = -(((w:ℝ)-q g)*m) := by
    rw [Measure.volume_eq_prod,setIntegral_prod _ hk.int.integrableOn]
    simp only [integral_add (integrable_const _) b.bd.int.integrableOn,setIntegral_const,smul_eq_mul,
      b.onE,massIoo a.last.le]
    erw [integral_add (b.bd.int.const_mul _).integrableOn (integrable_const _),
      integral_const_mul,hh,setIntegral_const,smul_eq_mul,measureReal_union hs measurableSet_Ioo,
      massIoo a.order.le,massIoo a.last.le]
    unfold q;ring
  have hu : (∫ v in J g l ×ˢ H g l r,F v.2 * outgoingTrace g l v) =
      ∫ x in H g l r,F x*kLength g l x := by
    rw [Measure.volume_eq_prod,← setIntegral_prod_swap,
      setIntegral_prod _ (hc.comp measurable_swap).int.integrableOn]
    simp only [Prod.swap_prod_mk,integral_const_mul]
    rfl
  erw [integral_congr_ae (back_charge a b),integral_add (hi.mul_const _) (hj.mul_const _),
    integral_mul_const,integral_mul_const,integral_indicator (measurableSet_Ioo.prod (H_meas _ _ _)),
    integral_indicator (he.prod measurableSet_Ioo),hv,hu]
  ring

theorem reflected_bound (hd : Measurable ρ) :
    0 ≤ (u g*m - (∫ x in H g l r,F x*kLength g l x))*
      ((u g-Large.gap g)*m - (∫ x in H g l r,F x*P₀ g l (ρ x))) +
      u g*(height g l + ((w:ℝ)-(σ l:ℝ)))*m^2 := by
  have he := quad a.meas a.opt b.bd b.mean
  rw [unused a b,middle_total a b hd,front_total a b hd,back_total a b] at he
  change 0 ≤ _ + u g*(((σ l:ℝ)-(1-t g)) + ((w:ℝ)-(σ l:ℝ)))*m^2
  unfold u Large.gap at *
  linarith only [he]

#print axioms reflected_bound
end Colouring.Continuum.Residual.Arms
