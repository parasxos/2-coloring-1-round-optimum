module

public import StrictCubic

@[expose] public section


/-!
E06. Low rectangle bound including the support of the cubic term.
The charge can be any nonnegative amount up to the unused width on
the first w ranks. A zero charge recovers both global estimates.
-/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Intermediate
open ZPlateau
variable {f : Rule} {w : I} {z : ℝ}

private lemma hinge {r a d k v : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hk : 0 ≤ k)
    (hd : 0 ≤ d) (hd' : min r k + d ≤ k) (hv : v ≤ d) (hv' : r+a ≤ k → v = 0) :
    k*(max (r+a-k) 0 + v) ≤ min a k*(min r k + d) + k*(max (r-k) 0 + max (a-k) 0) := by
  rcases le_total (r+a) k with h|h
  · rw [hv' h,max_eq_right (sub_nonpos.mpr h),zero_add,mul_zero]
    exact add_nonneg (mul_nonneg (le_min ha hk) (add_nonneg (le_min hr hk) hd))
      (mul_nonneg hk (add_nonneg (le_max_right _ _) (le_max_right _ _)))
  have split (b : ℝ) : min b k + max (b-k) 0 = b := by
    rcases le_total b k with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),add_zero]
    · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h),add_sub_cancel]
  rw [max_eq_left (sub_nonneg.mpr h)]
  linarith only [mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr (min_le_right a k)),
    mul_le_mul_of_nonneg_left hv hk,congrArg (k * ·) (split r),congrArg (k * ·) (split a)]

private def surcharge (w : I) (z : ℝ) := (Iio w).indicator (fun _ => z)

private lemma point_joint (h : Selected f) (hz : 0 ≤ z)
    (cap : ∀ᵐ b, b < w → clipped f b + z ≤ u f) :
    ∀ᵐ p, p ∈ lowRect f →
      u f*(penFn f 1 p + z*indicatorCost f w p) ≤
        clipped (flipOuter f) p.1*(clipped f p.2+surcharge w z p.2) +
          u f*(extra f p.2+extra (flipOuter f) p.1) := by
  have hf := flipOuter_meas h.meas
  have ha := flipOuter_alt h.alt
  have hm := flipOuter_minimal h.meas h.min
  filter_upwards [low_sign h.meas h.alt h.response,
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae (width_range hf ha hm),
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae
      ((width_range h.meas h.alt h.min).and cap)] with p hs ha' hb
  intro l
  have h₁ : 0 ≤ surcharge w z p.2 := indicator_nonneg (fun _ _ => hz) _
  have h₂ : clipped f p.2+surcharge w z p.2 ≤ u f := by
    by_cases hw : p.2 ∈ Iio w
    · rw [surcharge,indicator_of_mem hw]
      exact hb.2 hw
    rw [surcharge,indicator_of_notMem hw,add_zero]
    exact min_le_right _ _
  have h₃ : z*indicatorCost f w p ≤ surcharge w z p.2 := by
    by_cases he : p ∈ occupied f w
    · rw [indicatorCost,indicator_of_mem he,Pi.one_apply,mul_one,surcharge,
        indicator_of_mem (show p.2 ∈ Iio w from he.1)]
    rw [indicatorCost,indicator_of_notMem he,mul_zero]
    exact h₁
  rw [pen_value,widthSum,clipped,clipped,extra,extra,u_flip]
  refine hinge (hb.1 l.2).1 (ha' l.1).1 (upos h).le h₁ h₂ h₃ ?_
  intro hu
  have hn : p ∉ occupied f w := by
    intro hp
    have hh : wL f p.2+wL (flipOuter f) p.1 < 1 := hs.mp hp.2
    unfold width u t q at hu
    linarith only [hu,hh]
  rw [indicatorCost,indicator_of_notMem hn,mul_zero]

lemma joint_raw (h : Selected f) (hw : w ≤ lowerCut f) (hz : 0 ≤ z)
    (cap : ∀ᵐ b, b < w → clipped f b + z ≤ u f) :
    u f*(penalty f 1 + z*occupancy f w) ≤
      (area (flipOuter f)-overflow f)*(area f-overflow f+(w:ℝ)*z) +
        u f*(t f*overflow f+q f*overflow f) := by
  have hf := flipOuter_meas h.meas
  have ha := flipOuter_alt h.alt
  have hm := flipOuter_minimal h.meas h.min
  have ia := clip_int h.meas h.alt
  have ib := clip_int hf ha
  have ic : Integrable (surcharge w z) volume := (integrable_const z).indicator measurableSet_Iio
  have ie := extra_int h.meas h.alt
  have ie' := extra_int hf ha
  have ix : Integrable (fun p : I × I => extra f p.2+extra (flipOuter f) p.1) volume :=
    (ie.comp_snd volume).add (ie'.comp_fst volume)
  have ig := (cost_int h.meas w).const_mul z
  have ip := pen_int h.meas h.alt 1
  have hh : (∫ p in lowRect f, u f*(penFn f 1 p + z*indicatorCost f w p)) ≤
      ∫ p in lowRect f, clipped (flipOuter f) p.1*(clipped f p.2+surcharge w z p.2) +
        u f*(extra f p.2+extra (flipOuter f) p.1) :=
    setIntegral_mono_on_ae (((ip.add ig).const_mul _).integrableOn)
      ((ib.mul_prod (ia.add ic)).add (ix.const_mul _)).integrableOn (lowRect_meas _)
      (point_joint h hz cap)
  have hsc : (∫ b in Iio (lowerCut f), surcharge w z b) = (w:ℝ)*z := by
    rw [surcharge,setIntegral_indicator measurableSet_Iio,
      inter_eq_self_of_subset_right (Iio_subset_Iio hw),setIntegral_const,smul_eq_mul,massIio]
  erw [integral_const_mul,integral_add ip.integrableOn ig.integrableOn,
    pen_rect h.meas h.alt,integral_const_mul,
    integral_add (ib.mul_prod (ia.add ic)).integrableOn (ix.const_mul _).integrableOn,
    integral_const_mul,rect_add f ie ie',extra_eq h.meas h.alt h.min,extra_eq hf ha hm,
    lowRect,setIntegral_prod_mul (f:=clipped (flipOuter f))
      (g:=fun b => clipped f b+surcharge w z b),
    integral_add ia.integrableOn ic.integrableOn,hsc,clip_eq h.meas h.alt h.min,
    clip_eq hf ha hm,← h.overflow_control.1] at hh
  exact hh

theorem clipped_product (h : Selected f) :
    u f * (penalty f 1-(q f+t f)*overflow f) ≤ (area f-overflow f)*(area (flipOuter f)-overflow f) := by
  have he := joint_raw h le_rfl (le_refl (0:ℝ))
    (Eventually.of_forall fun _ _ => by rw [add_zero]; exact min_le_right _ _)
  linarith only [he]

theorem clipped_upper (h : Selected f) :
    penalty f 1-(q f+t f)*overflow f ≤ q f*(area (flipOuter f)-overflow f) := by
  apply le_of_mul_le_mul_left _ (upos h)
  apply (clipped_product h).trans
  exact (mul_le_mul_of_nonneg_right (clip_upper h) (clipped_nonneg h).2).trans_eq (by ring)

theorem Crossing.joint_bound (c : Crossing f w) (h : Selected f)
    (hw : lowerCut (flipOuter f) < w) :
    u f*((w:ℝ)*penalty f 1+((w:ℝ)-t f)*cubic f (lowerCut (flipOuter f)) w) ≤
      (w:ℝ)*((q f+t f)*(q f-w)+(area f-overflow f)+(w:ℝ)*((w:ℝ)-t f))*
        (area (flipOuter f)-overflow f) := by
  have hz : 0 ≤ (w:ℝ)-t f := sub_nonneg.mpr c.lo
  have cap : ∀ᵐ b, b < w → clipped f b+((w:ℝ)-t f) ≤ u f := by
    filter_upwards [width_trace h.meas h.alt h.min] with b hb
    intro hl
    have hr : clipped f b ≤ (upperTrace f b:ℝ)-q f :=
      (min_le_left _ _).trans_eq (hb (hl.trans_le c.hi))
    unfold u
    linarith only [hr,c.left hw b hl]
  have r := mul_le_mul_of_nonneg_left (joint_raw h c.hi hz cap) w.2.1
  have v := mul_le_mul_of_nonneg_left (cubic_bound h c.hi) (mul_nonneg (upos h).le hz)
  have l := mul_le_mul_of_nonneg_left (c.overflow_bound h hw)
    (mul_nonneg w.2.1 (add_nonneg (qpos h).le (tpos h).le))
  linarith only [r,v,l]

#print axioms clipped_product
#print axioms clipped_upper
#print axioms Crossing.joint_bound
end Colouring.Continuum.Intermediate
