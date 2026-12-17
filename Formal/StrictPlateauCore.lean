module

public import StrictPlateauMissing

@[expose] public section


/-! Z07. On the central interval the two factors in the curve functional
are either controlled by the endpoint widths or by missing area. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.ZPlateau

variable {f : Rule}

lemma curve (f : Rule) (i : I) :
    curveProduct f i = (A f i-b f i)*(B f i-a f i) := by
  unfold curveProduct A B a b tailWidth
  ring

lemma curve_meas (ha : Alternating f) : Measurable (curveProduct f) := by
  simp_rw [funext (curve f)]
  exact ((mA f).sub (mb ha)).mul ((mB f).sub (ma ha))

lemma curve_int (ha : Alternating f) : Integrable (curveProduct f) volume := by
  apply Integrable.of_bound (curve_meas ha).aestronglyMeasurable 1
  filter_upwards with i
  rw [Real.norm_eq_abs,curve,abs_mul]
  have h₁ := A_box f i
  have h₂ := B_box f i
  have h₃ := a_box f i
  have h₄ := b_box f i
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans ?_
  · exact abs_le.mpr ⟨by linarith [h₁.1,h₄.2],by linarith [h₁.2,h₄.1]⟩
  · exact abs_le.mpr ⟨by linarith [h₂.1,h₃.2],by linarith [h₂.2,h₃.1]⟩

lemma core_pointwise (h : Selected f) {i : I} (hi : i ∈ core f) :
    curveProduct f i ≤ (1-E f)*(1-D f)*(A f i*B f i) + missing f i := by
  obtain ⟨ha,hb,da,at',eb,bq⟩ := core_bounds h hi
  obtain ⟨d₀,d₁,e₀,e₁,_⟩ := shape h
  have na := (A_box f i).1
  have nb := (B_box f i).1
  have he : E f*A f i ≤ b f i :=
    (mul_le_mul_of_nonneg_left ha e₀).trans ((div_mul_cancel₀ _ (qpos h).ne').trans_le eb)
  have hd : D f*B f i ≤ a f i :=
    (mul_le_mul_of_nonneg_left hb d₀).trans ((div_mul_cancel₀ _ (tpos h).ne').trans_le da)
  have he' : A f i-b f i ≤ (1-E f)*A f i := by linarith only [he]
  have hd' : B f i-a f i ≤ (1-D f)*B f i := by linarith only [hd]
  rw [curve,mul_mul_mul_comm (1-E f) (1-D f),missing]
  have l := mul_nonneg (sub_nonneg.mpr e₁) na
  have r := mul_nonneg (sub_nonneg.mpr d₁) nb
  have m := sub_nonneg.mpr ha
  have n := sub_nonneg.mpr hb
  rcases le_total (a f i) (B f i) with k|k
  · exact (mul_le_mul he' hd' (sub_nonneg.mpr k) l).trans (le_add_of_nonneg_right (mul_nonneg m n))
  · rw [← neg_mul_neg,neg_sub,neg_sub]
    exact (mul_le_mul (sub_le_sub_right bq _) (sub_le_sub_right at' _)
      (sub_nonneg.mpr k) m).trans (le_add_of_nonneg_left (mul_nonneg l r))

theorem central_bound (h : Selected f) :
    (∫ i in core f, curveProduct f i) ≤ (1-E f)*(1-D f)*j f + scale f*(1-s f)^2 := by
  apply le_trans _ (add_le_add (le_refl _) (missing_bound h))
  rw [core_j h,← integral_const_mul,← integral_add
    ((int_mul (mA f) (mB f) (A_box f) (B_box f)).const_mul _).integrableOn
    (missing_int _).integrableOn]
  exact setIntegral_mono_on (curve_int h.alt).integrableOn
    (((int_mul (mA f) (mB f) (A_box f) (B_box f)).const_mul _).add (missing_int f)).integrableOn
    measurableSet_Ioo (fun _ hi => core_pointwise h hi)

#print axioms central_bound
end Colouring.Continuum.ZPlateau
