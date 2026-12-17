module

public import StrictChildCauchy

@[expose] public section


/-!
E05. The weighted triangle in inward coordinates on the normalized
child. The coefficient K may be any common upper bound for W and
its total mass divided by the shortest shell length.
-/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Child

variable {f : Rule} {t r : I} {τ α K : ℝ} {W : I → ℝ}

def weight (f : Rule) (W : I → ℝ) (t x : I) := ∫ z, W z*bits f (z,x,t)
def triangle (f : Rule) (W : I → ℝ) (r t : I) := ∫ x in Ioo t r, weight f W t x

lemma bits_int (hf : Measurable f) (x t : I) :
    Integrable (fun z => bits f (z,x,t)) volume :=
  Integrable.of_bound ((bits_meas hf).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (bits_bounds _ _).1]; exact (bits_bounds _ _).2)

lemma weight_cap (W₀ : ∀ z, 0 ≤ W z) (Wi : Integrable W volume) (f : Rule) (x t : I) :
    weight f W t x ≤ ∫ z, W z :=
  integral_mono_of_nonneg (Eventually.of_forall fun z => mul_nonneg (W₀ z) (bits_bounds _ _).1)
    Wi (Eventually.of_forall fun z => mul_le_of_le_one_right (W₀ z) (bits_bounds _ _).2)

lemma weight_bound (hf : Measurable f) (ha : Alternating f)
    (W₀ : ∀ z, 0 ≤ W z) (Wi : Integrable W volume) (W₁ : ∀ z, W z ≤ K)
    (Wt : (∫ z, W z) ≤ K*(1-(t:ℝ))) (x : I) : weight f W t x ≤ K*G f t x := by
  by_cases h : f (t,x,t) = true
  · have eq : G f t x = 1-(t:ℝ) := by
      have e : (∫ z in Ioi t, bits f (z,x,t)) = ∫ _ in Ioi t, (1:ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro z hz
        exact indicator_of_mem (show (z,x,t) ∈ event f from Bool.le_iff_imp.mp
          (ha (le_of_lt hz) le_rfl le_rfl) h) _
      rw [G,e,setIntegral_const,smul_eq_mul,mul_one,measureReal_def,unitInterval.volume_Ioi,
        ENNReal.toReal_ofReal (sub_nonneg.mpr t.2.2)]
    rw [eq]
    exact (weight_cap W₀ Wi f x t).trans Wt
  rw [G,← integral_const_mul,← integral_indicator measurableSet_Ioi]
  refine integral_mono_of_nonneg (Eventually.of_forall fun z =>
    mul_nonneg (W₀ z) (bits_bounds f (z,x,t)).1)
    (((bits_int hf x t).const_mul K).indicator measurableSet_Ioi) ?_
  filter_upwards with z
  by_cases hz : t < z
  · rw [indicator_of_mem (show z ∈ Ioi t from hz)]
    exact mul_le_mul_of_nonneg_right (W₁ z) (bits_bounds _ _).1
  have hn : (z,x,t) ∉ event f := fun u => h
    (Bool.le_iff_imp.mp (ha (le_of_not_gt hz) le_rfl le_rfl) u)
  rw [indicator_of_notMem (show z ∉ Ioi t from hz),bits,indicator_of_notMem hn,mul_zero]

lemma G_meas (hf : Measurable f) (t : I) : Measurable (G f t) :=
  (show Measurable (fun p : I × I => bits f (p.2,p.1,t)) from
    (bits_meas hf).comp (by fun_prop)).stronglyMeasurable.integral_prod_right'.measurable

lemma G_box (hf : Measurable f) (t x : I) : G f t x ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun _ => (bits_bounds _ _).1),?_⟩
  have m := integral_mono ((bits_int hf x t).integrableOn (s:=Ioi t))
    (integrable_const 1) (fun _ => (bits_bounds _ _).2)
  rw [setIntegral_const,smul_eq_mul,mul_one] at m
  exact m.trans measureReal_le_one

lemma outer_int (hf : Measurable f) (t : I) (τ : ℝ) :
    Integrable (fun x => max (R f t x-τ) 0*G f t x) volume := by
  have h : Integrable (R f t) volume := by
    refine Integrable.of_bound (R_meas hf _).aestronglyMeasurable 1 ?_
    filter_upwards with x
    have e : 0 ≤ R f t x := integral_nonneg (fun _ => (bits_bounds _ _).1)
    rw [Real.norm_eq_abs,abs_of_nonneg e]
    apply le_trans _ (measureReal_le_one (μ:=volume) (s:=Ioi t))
    have m : R f t x ≤ ∫ _ in Ioi t, (1:ℝ) :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => (bits_bounds _ _).1)
        (integrable_const 1) (Eventually.of_forall fun _ => (bits_bounds _ _).2)
    rwa [setIntegral_const,smul_eq_mul,mul_one] at m
  exact ((h.sub (integrable_const τ)).sup (integrable_const 0)).mul_bdd
    (G_meas hf _).aestronglyMeasurable (c:=1) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (G_box hf _ _).1]; exact (G_box hf _ _).2)

theorem triangle_price (hf : Measurable f) (ha : Alternating f)
    (W₀ : ∀ z, 0 ≤ W z) (Wi : Integrable W volume) (W₁ : ∀ z, W z ≤ K)
    (Wt : (∫ z, W z) ≤ K*(1-(t:ℝ))) (r : I) (τ : ℝ) (hα : 0 < α) :
    triangle f W r t ≤ (∫ z, W z)*β f τ α r t + K/α*outer f τ t := by
  have hm := bad_meas hf τ α r t
  have hK := (W₀ 0).trans (W₁ 0)
  have hc : 0 ≤ K/α := div_nonneg hK hα.le
  let D := bad f τ α r t
  let A := ∫ z, W z
  let F (x : I) := max (R f t x-τ) 0*G f t x
  have hp (x : I) : 0 ≤ F x := mul_nonneg (le_max_right _ _) (G_box hf t x).1
  have he : triangle f W r t ≤ ∫ x in Ioi t,
      D.indicator (fun _ => A) x + K/α*F x := by
    rw [triangle,← integral_indicator measurableSet_Ioo,← integral_indicator measurableSet_Ioi]
    refine integral_mono_of_nonneg (Eventually.of_forall (indicator_nonneg fun _ _ =>
      integral_nonneg (fun z => mul_nonneg (W₀ z) (bits_bounds _ _).1)))
      ((((integrable_const _).indicator hm).add ((outer_int hf t τ).const_mul _)).indicator
        measurableSet_Ioi) ?_
    filter_upwards with x
    by_cases h : x ∈ Ioo t r
    · rw [indicator_of_mem h,indicator_of_mem (show x ∈ Ioi t from h.1)]
      by_cases d : x ∈ D
      · rw [indicator_of_mem d]
        exact (weight_cap W₀ Wi f x t).trans (le_add_of_nonneg_right (mul_nonneg hc (hp x)))
      rw [indicator_of_notMem d,zero_add]
      apply (weight_bound hf ha W₀ Wi W₁ Wt x).trans
      have l : α ≤ max (R f t x-τ) 0 :=
        le_max_of_le_left (le_sub_iff_add_le'.mpr (le_of_not_gt fun k => d ⟨h,k⟩))
      have c := mul_le_mul_of_nonneg_left l hc
      rw [div_mul_cancel₀ _ hα.ne'] at c
      unfold F
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right c (G_box hf _ _).1
    rw [indicator_of_notMem h]
    exact indicator_nonneg (fun y _ => add_nonneg
      (indicator_nonneg (fun _ _ => integral_nonneg W₀) y) (mul_nonneg hc (hp y))) x
  have hs : D ⊆ Ioi t := fun _ h => h.1.1
  have i : Integrable F volume := outer_int hf t τ
  have j : Integrable (D.indicator (fun _ => A)) volume := (integrable_const _).indicator hm
  rw [integral_add j.integrableOn (i.const_mul _).integrableOn,setIntegral_indicator hm,inter_eq_self_of_subset_right hs,
    setIntegral_const,smul_eq_mul,mul_comm _ A,integral_const_mul] at he
  exact he

theorem triangle_bound (hf : Measurable f) (ha : Alternating f)
    (W₀ : ∀ z, 0 ≤ W z) (Wi : Integrable W volume) (W₁ : ∀ z, W z ≤ K)
    (Wr : (∫ z, W z) ≤ K*(1-(r:ℝ))) (hr : r < 1) (hp : 0 < τ) (hα : 0 < α)
    (hl : 1.21*τ ≤ 1-(r:ℝ)) (hk : τ+α < 1-(r:ℝ)) :
    (∫ t in Iic r, triangle f W r t) ≤
      (∫ z, W z)*Real.sqrt ((r:ℝ)*loss f τ/(τ*(1-(τ+α)/(1-(r:ℝ))))) +
      K/α*loss f τ := by
  have hK := (W₀ 0).trans (W₁ 0)
  have hc : 0 < τ*(1-(τ+α)/(1-(r:ℝ))) :=
    mul_pos hp (sub_pos.mpr ((div_lt_one (show 0 < 1-(r:ℝ) from sub_pos.mpr hr)).mpr hk))
  apply charge_sum hf hp hr (integral_nonneg W₀) (div_nonneg hK hα.le) hc
  intro t ht
  have he := signed_loss hf ha ht hr hp hα.le hl hk.le
  have h₀ : 0 ≤ outer f τ t := integral_nonneg
    (fun x => mul_nonneg (le_max_right _ _) (G_box hf t x).1)
  have Wt := Wr.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (show (t:ℝ) ≤ r from ht) 1) hK)
  refine ⟨β f τ α r t,(le_add_of_nonneg_right h₀).trans he,?_⟩
  apply (triangle_price hf ha W₀ Wi W₁ Wt r τ hα).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (mul_nonneg hc.le (sq_nonneg _))).trans he) (div_nonneg hK hα.le))

#print axioms triangle_bound
end Colouring.Continuum.Child
