module

public import SharpProjectionTotal

@[expose] public section


/-! P08. On the central interval the second tail is constant.
Use the clipped signed inequality directly on the first trace. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open ZPlateau Intermediate

variable {f : Rule}

lemma projection_central (h : Selected f) (hn : volume {p | threshold f p = 1} ≠ 0)
    (hu : t f < aCut f) (hv : bCut f < q f) :
    (∫ i in core f, curveProduct f i) ≤ j f +
      t f*(∫ i in Iio (bRank f), width f i) - bCut f*Y f := by
  let g := fun i => max (bCut f-A f i) 0
  have im : Integrable g volume :=
    ((integrable_const _).sub (inverse_integrable f)).sup (integrable_const _)
  have ih := int_mul (mA f) (mB f) (A_box f) (B_box f)
  have iB := int_unit (mB f) (B_box f)
  have he : (∫ i in core f, curveProduct f i) ≤
      ∫ i in core f, A f i*ZPlateau.B f i + t f*g i - bCut f*ZPlateau.B f i := by
    refine setIntegral_mono_on (curve_int h.alt).integrableOn
      ((ih.add (im.const_mul _)).sub (iB.const_mul _)).integrableOn measurableSet_Ioo ?_
    intro i hi
    have hu' : σ i < edgeInv f :=
      (show 1-(i:ℝ) < 1-q f+t f/2 by
        linarith only [show q f < (i:ℝ) from hi.1,tpos h]).trans (edge_lower_bound h hn hu hv)
    have hb : b f i = bCut f := congrArg (1-·) (edge_band h hn hu hv (core_flip hi).1 hu')
    have ha := (core_bounds h hi).2.2.2.1
    have h₀ : a f i*(bCut f - A f i) ≤ t f*g i :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (a_box f i).1).trans
        (mul_le_mul_of_nonneg_right ha (le_max_right _ _))
    rw [curve,hb]
    linarith only [h₀]
  erw [integral_sub (ih.add (im.const_mul _)).integrableOn (iB.const_mul _).integrableOn,
    integral_add ih.integrableOn (im.const_mul _).integrableOn,
    integral_const_mul,integral_const_mul,← core_j h,← Y] at he
  exact he.trans (sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (projection_left_mass h hv) (tpos h).le)) le_rfl)

lemma projection_j (h : Selected f) (ho : overflow f = 0) :
    j f ≤ q f*t f*u f - t f*area f - (q f-area f/u f)*area (flipOuter f) := by
  have hs := s_id h
  have hr := r_id h
  rw [ho,sub_zero] at hs
  rw [T₀,ho,sub_zero] at hr
  refine (projection_product h).trans_eq ?_
  rw [hs,hr]
  field_simp [(upos h).ne']

lemma projection_sum (h : Selected f) (hn : volume {p | threshold f p = 1} ≠ 0)
    (hu : t f < aCut f) (hv : bCut f < q f) :
    j f+H f ≤ (t f+bCut f) * (u f*(q f-bCut f) -
      (∫ x in Ioo (bRank f) (lowerCut f), width f x)) -
      (q f-bCut f-area f/u f)*area (flipOuter f) := by
  have h₀ : d f = 0 := by
    have hg : upperCut f < (edge f:ℝ) := show upperCut f < 1-t f from lt_sub_comm.mp hu
    unfold d tailWidth
    rw [upper_after_cut h.alt hg,show ((1:I):ℝ) = 1 from rfl,sub_self]
  have h₁ := normal_right h.meas h.alt h.min hn (Or.inl hu.le)
  rw [h₀,zero_mul] at h₁
  have h₂ := projection_central h hn hu hv
  have h₃ := projection_low_tail h hn hu hv
  have h₄ : area f = (∫ i in Iio (bRank f), width f i) +
      (∫ i in Ioo (bRank f) (lowerCut f), width f i) :=
    initial_split (width_int h.meas h.alt) hv.le
  have ho := projection_overflow h hn hu hv
  rw [Y_clip h,T₀,ho,sub_zero] at h₂
  linarith only [h.identity,decomposition h,h₁,h₂,h₃,
    congrArg (fun z => t f*z) h₄,projection_j h ho]

#print axioms projection_sum
end Colouring.Continuum
