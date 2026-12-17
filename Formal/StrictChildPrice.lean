module

public import StrictChildRaw

@[expose] public section


/-! E05. The signed charge for an exterior rank and the measure of
rows whose degree falls below price plus alpha are controlled jointly. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Child

variable {f : Rule} {t r : I} {τ α : ℝ}

def R (f : Rule) (t x : I) := ∫ y in Ioi t, bits f (x,t,y)
def G (f : Rule) (t x : I) := ∫ y in Ioi t, bits f (y,x,t)
def outer (f : Rule) (τ : ℝ) (t : I) := ∫ x in Ioi t, max (R f t x-τ) 0*G f t x
def bad (f : Rule) (τ α : ℝ) (r t : I) :=
  Ioo t r ∩ {x | R f t x < τ+α}
def β (f : Rule) (τ α : ℝ) (r t : I) := volume.real (bad f τ α r t)

lemma R_meas (hf : Measurable f) (t : I) : Measurable (R f t) :=
  (show Measurable (fun p : I × I => bits f (p.1,t,p.2)) from
    (bits_meas hf).comp (by fun_prop)).stronglyMeasurable.integral_prod_right'.measurable

lemma bad_meas (hf : Measurable f) (τ α : ℝ) (r t : I) :
    MeasurableSet (bad f τ α r t) :=
  measurableSet_Ioo.inter (measurableSet_lt (R_meas hf _) measurable_const)

lemma law_integral (t : I) (F : I → ℝ) :
    (∫ x, F (max t x) ∂law t) = (∫ x in Ioi t, F x) / (1-(t:ℝ)) := by
  unfold law ProbabilityTheory.cond
  rw [integral_smul_measure,unitInterval.volume_Ioi, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sub_nonneg.mpr t.2.2),smul_eq_mul,div_eq_inv_mul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  exact fun x hx => congrArg F (max_eq_right (le_of_lt hx))

lemma law_mass {D : Set I} (hd : MeasurableSet D) (hs : D ⊆ Ioi t) :
    (law t).real D = volume.real D/(1-(t:ℝ)) := by
  rw [← integral_indicator_one hd,law,ProbabilityTheory.cond,integral_smul_measure,
    unitInterval.volume_Ioi,ENNReal.toReal_inv,ENNReal.toReal_ofReal (sub_nonneg.mpr t.2.2),
    smul_eq_mul,integral_indicator_one hd,measureReal_def,Measure.restrict_apply hd,
    inter_eq_self_of_subset_left hs,div_eq_inv_mul,measureReal_def]

lemma row_scale (hf : Measurable f) (ha : Alternating f) (t x : I) :
    (slice hf ha t).row (law t) x = R f t (max t x)/(1-(t:ℝ)) :=
  law_integral t (fun y => bits f (max t x,t,y))

lemma right_scale (hf : Measurable f) (ha : Alternating f) (t x : I) :
    (slice hf ha t).right (law t) x = G f t (max t x)/(1-(t:ℝ)) :=
  law_integral t (fun y => bits f (y,max t x,t))

lemma outer_price (hf : Measurable f) (ha : Alternating f) (ht : t < 1) (hp : 0 < τ) :
    outer f τ t ≤ τ*(1-(t:ℝ))^2*(slice hf ha t).charges (law t) ((1-(t:ℝ))/τ) := by
  have := prob ht
  let S := slice hf ha t
  let z := (1-(t:ℝ))/τ
  let ν := law t
  have hl : 0 ≤ ∫ x, Sharp.Child.charge z (S.left ν) (S.col ν) x ∂ν :=
    integral_nonneg (fun x => mul_nonneg (le_max_right _ _) (S.left_bounds ν x).1)
  have h : outer f τ t = τ*(1-(t:ℝ))^2 *
      ∫ x, Sharp.Child.charge z (S.right ν) (S.row ν) x ∂ν := by
    let B (x : I) := max (R f t x-τ) 0*G f t x
    have hs : 0 < 1-(t:ℝ) := sub_pos.mpr ht
    have e (x : I) : Sharp.Child.charge z (S.right ν) (S.row ν) x =
        B (max t x)/(τ*(1-(t:ℝ))) := by
      unfold Sharp.Child.charge S ν z B
      rw [row_scale,right_scale]
      have h₀ : (1-(t:ℝ))/τ*(R f t (max t x)/(1-(t:ℝ)))-1 =
          (R f t (max t x)-τ)/τ := by field_simp
      rw [h₀,← zero_div τ,max_div_div_right hp.le,zero_div]
      field_simp
    simp_rw [e,integral_div]
    rw [law_integral t B]
    change (∫ x in Ioi t, B x) = _
    field_simp
  rw [h,Sharp.Child.Shell.charges]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hl) (mul_nonneg hp.le (sq_nonneg _))

lemma bad_mass (_hf : Measurable f) (ht : t ≤ r) (hr : τ+α ≤ 1-(r:ℝ)) :
    β f τ α r t ≤ 1-(t:ℝ)-(τ+α) := by
  have h : β f τ α r t ≤ volume.real (Ioo t r) := measureReal_mono inter_subset_left
  rw [measureReal_def,unitInterval.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr ht)] at h
  linarith

theorem signed_loss (hf : Measurable f) (ha : Alternating f)
    (ht : t ≤ r) (hr : r < 1) (hp : 0 < τ) (hα : 0 ≤ α)
    (hl : 1.21*τ ≤ 1-(r:ℝ)) (hk : τ+α ≤ 1-(r:ℝ)) :
    τ*(1-(τ+α)/(1-(r:ℝ)))*(β f τ α r t)^2 + outer f τ t ≤ raw f τ t := by
  have ht' := ht.trans_lt hr
  have hs : 0 < 1-(t:ℝ) := sub_pos.mpr ht'
  have k : 0 < 1-(r:ℝ) := sub_pos.mpr hr
  have he : 1-(r:ℝ) ≤ 1-(t:ℝ) := sub_le_sub_left (show (t:ℝ) ≤ r from ht) _
  have := prob ht'
  let c := (τ+α)/(1-(t:ℝ))
  have hz : 1.21 ≤ (1-(t:ℝ))/τ := (le_div_iff₀ hp).mpr (hl.trans he)
  have h₀ : c ≤ 1 := (div_le_one hs).mpr (hk.trans he)
  have hd := bad_meas hf τ α r t
  have hmass := law_mass hd (t:=t) (fun _ hx => hx.1.1)
  have eq : (law t).real (bad f τ α r t) = β f τ α r t/(1-(t:ℝ)) := hmass
  have hbad (x : I) (hx : x ∈ bad f τ α r t) : (slice hf ha t).row (law t) x < c := by
    rw [row_scale,max_eq_right hx.1.1.le]
    exact (div_lt_div_iff_of_pos_right hs).mpr hx.2
  have hu (x : I) (hx : x ∈ bad f τ α r t) : (slice hf ha t).U x = 0 := by
    have h₁ := (hbad x hx).trans_le h₀
    by_contra hn
    have h₂ : (slice hf ha t).U x = 1 := by
      change bits f (max t x,t,t) = 1
      change bits f (max t x,t,t) ≠ 0 at hn
      simp only [bits,indicator,Pi.one_apply] at hn ⊢
      split_ifs at hn ⊢ <;> simp_all
    have h₃ : (slice hf ha t).U x ≤ (slice hf ha t).row (law t) x := by
      have m := (slice hf ha t).UB
      have e : Integrable ((slice hf ha t).B x) (law t) :=
        Integrable.of_bound ((slice hf ha t).hB.comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
          (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs,abs_of_nonneg ((slice hf ha t).B' x y).1]
            exact ((slice hf ha t).B' x y).2)
      simpa only [Sharp.Child.Shell.row,integral_const,probReal_univ,one_smul] using
        integral_mono (integrable_const _) e (fun y => m y x)
    exact h₁.not_ge (h₂.symm.trans_le h₃)
  have z : 1/((1-(t:ℝ))/τ) ≤ c := by
    rw [one_div,inv_div]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hα) hs.le
  have hd' : (law t).real (bad f τ α r t) ≤ 1-c := by
    rw [eq]
    unfold c
    field_simp
    linarith only [bad_mass hf ht hk]
  have hw := (slice hf ha t).defect (law t) hd hz (fun x hx => (hbad x hx).le) hu z hd'
  rw [eq] at hw
  rw [scale_eq hf ha ht' hp]
  apply le_trans _ (mul_le_mul_of_nonneg_left hw (mul_nonneg hp.le (sq_nonneg _)))
  rw [mul_add]
  refine add_le_add ?_ (outer_price hf ha ht' hp)
  have H : c ≤ (τ+α)/(1-(r:ℝ)) := div_le_div_of_nonneg_left (by positivity) k he
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_left H 1) hp.le) (sq_nonneg _)).trans_eq
  field_simp

#print axioms signed_loss
end Colouring.Continuum.Child
