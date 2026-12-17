module

public import SharpTailArea

@[expose] public section


/-! Refined tail correction. Before the last p ranks we retain the
saving from the opposite trace on the reflected input. -/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

variable {f : Rule} {s : I}

theorem tail_product_refined (ha : Alternating f) {l : I}
    (hℓ : s < l) (hlt : l ≤ lowerCut (flipOuter f))
    (hpℓ : middleMin s f ≤ (l:ℝ)-s)
    (hl : Removal.Flat (flipOuter f) s)
    (hi : ∀ᵐ y : I, y < lowerCut (flipOuter f) →
      width (flipOuter f) y = (upperTrace (flipOuter f) y:ℝ) - lowerCut (flipOuter f))
    (hu : ∀ᵐ y : I, y < lowerCut (flipOuter f) →
      width (flipOuter f) y ≤ 1 - (lowerCut f:ℝ) - (lowerCut (flipOuter f):ℝ) + (s:ℝ))
    (hr : ∀ᵐ y : I, y < lowerCut f →
      upperTrace f y ≤ reflectAbove s (lowerCut (flipOuter f))) :
    let a := reflectAbove s (lowerCut (flipOuter f))
    let K := 1 - (lowerCut f:ℝ) - (lowerCut (flipOuter f):ℝ) + (s:ℝ)
    let h := (lowerCut (flipOuter f):ℝ) - (s:ℝ)
    let p := middleMin s f
    (∫ x in Ioo a 1, opposing s f x) - (∫ x in Ioo a 1, inverseCost s f x) ≤
      K*p*(h-p) - p*(area (flipOuter f)-p*(∫ y in Iio l, width (flipOuter f) y)/((l:ℝ)-s)) := by
  have ht := hℓ.le.trans hlt
  have ha'' := flipOuter_alt ha
  let q := lowerCut f
  let t := lowerCut (flipOuter f)
  let a := reflectAbove s t
  let K := 1 - (q:ℝ) - (t:ℝ) + (s:ℝ)
  let h := (t:ℝ) - s
  let p := middleMin s f
  have ha' : (a:ℝ) = 1+(s:ℝ)-t := reflectAbove_val ht
  have he : K = (a:ℝ) - q := by unfold K; rw [ha']; ring
  have hp : 0 ≤ p := le_min (sub_nonneg.mpr ht) (tailWidth_box _ _).1
  have hph : p ≤ h := min_le_left _ _
  have hpw : p ≤ tailWidth f a := min_le_right _ _
  let b : I := ⟨1-p,by linarith [(tailWidth_box f a).2],sub_le_self _ hp⟩
  have hb : (b:ℝ) = 1-p := rfl
  have hab : a ≤ b := by
    change (a:ℝ) ≤ 1 - p
    unfold h at hph
    linarith
  have h₀ (x : I) (hx : a < x) : (q:ℝ) ≤ inverseTrace f x := by
    have hh : Iio q ≤ᵐ[volume] {y | upperTrace f y ≤ x} := by
      filter_upwards [hr] with y hy
      exact fun h => (hy h).trans hx.le
    have h' := ENNReal.toReal_mono (measure_ne_top volume _) (measure_mono_ae hh)
    rw [unitInterval.volume_Iio,ENNReal.toReal_ofReal q.2.1] at h'
    exact h'
  have hsa : s ≤ a := reflectAbove_ge _ _
  let W := fun x => traceWidth (flipOuter f) (reflectAbove s x)
  let F := fun x => K*p - p*W x
  have local_bound (x : I) (hx : x ∈ Ioo a 1) :
      opposing s f x - inverseCost s f x ≤ (Ioo a b).indicator F x := by
    have hx' : reflectAbove s x < t := by
      change (reflectAbove s x:ℝ) < t
      rw [reflectAbove_val (hsa.trans hx.1.le)]
      linarith only [ha',show (a:ℝ) < x from hx.1]
    have hW : W x ≤ K := traceWidth_le ha'' hi hu hx'
    have hν : tailWidth (flipOuter f) (reflectAbove s x) = 1 - (t:ℝ) - W x := by
      unfold W t tailWidth traceWidth
      ring
    have hn := (tailWidth_box f x).1
    have hm := le_max_left (inverseTrace f x - (s:ℝ)) 0
    rw [opposing,inverseCost,← mul_sub]
    rcases lt_or_ge x b with hxb|hxb
    · rw [indicator_of_mem (show x ∈ Ioo a b from ⟨hx.1,hxb⟩)]
      have hp' : tailWidth f x ≤ p := by
        have h1 := tailWidth_anti ha hx.1.le
        have h2 : (a:ℝ) < b := hx.1.trans hxb
        have h3 : p < h := by unfold h; linarith only [h2,ha',hb]
        have h4 : p = min h (tailWidth f a) := rfl
        exact h1.trans_eq (min_eq_right (le_of_not_gt fun h' =>
          h3.ne (h4.trans (min_eq_left h'.le)))).symm
      have h' : (q:ℝ) ≤ inverseTrace f x := h₀ _ hx.1
      exact (mul_le_mul_of_nonneg_left (show tailWidth (flipOuter f) (reflectAbove s x) -
        max (inverseTrace f x - (s:ℝ)) 0 ≤ K - W x by linarith only [he,hν,hm,h',ha']) hn).trans
          ((mul_le_mul_of_nonneg_right hp' (sub_nonneg.mpr hW)).trans_eq (by unfold F; ring))
    · rw [indicator_of_notMem (show x ∉ Ioo a b from fun h' => h'.2.not_ge hxb)]
      have hs' : upperTrace f a ≤ x := by
        change (upperTrace f a:ℝ) ≤ x
        unfold tailWidth at hpw
        linarith only [hpw,hb,show (b:ℝ) ≤ x from hxb]
      have h' := le_inverseTrace ha hs'
      have hW' : 0 ≤ W x := sub_nonneg.mpr (lowerCut_le_upperTrace _
        (show (0:I) < reflectAbove s x from
          lt_of_lt_of_le (by
            change (0:ℝ) < (reflectAbove s x:ℝ)
            rw [reflectAbove_val (hsa.trans hx.1.le)]
            linarith only [s.2.1,show (x:ℝ) < 1 from hx.2]) le_rfl))
      exact mul_nonpos_of_nonneg_of_nonpos hn (by linarith only [hν,hm,h',ha',hW'])
  have iw : Integrable W volume := by
    refine Integrable.of_bound ((traceWidth_mono ha'').measurable.comp
      (reflectAbove_meas s)).aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun _ => traceWidth_abs _ _
  have iF : Integrable F volume := (integrable_const _).sub (iw.const_mul p)
  have ih : Integrable ((Ioo a b).indicator F) volume := iF.indicator measurableSet_Ioo
  have ho : Integrable (opposing s f) volume := opposing_int ha s
  have hh := setIntegral_mono_on (ho.sub (inverseCost_int ha s)).integrableOn ih.integrableOn
    (measurableSet_Ioo (a := a) (b := (1:I))) local_bound
  have hsub : Ioo a b ⊆ Ioo a (1:I) := fun _ h' => ⟨h'.1,h'.2.trans_le b.2.2⟩
  simp only [Pi.sub_apply] at hh
  unfold F at hh
  rw [integral_sub ho.integrableOn (inverseCost_int ha s).integrableOn,
    setIntegral_indicator measurableSet_Ioo,inter_eq_self_of_subset_right hsub,
    integral_sub (integrable_const _) (iw.const_mul p).integrableOn,
    setIntegral_const,smul_eq_mul,massIoo hab,integral_const_mul] at hh
  have hsb := hsa.trans hab
  have hb' : (reflectAbove s b:ℝ) - s = p := by
    rw [reflectAbove_val hsb,hb]
    ring
  have hbl : reflectAbove s b ≤ l := by
    change (reflectAbove s b:ℝ) ≤ l
    change p ≤ (l:ℝ)-s at hpℓ
    linarith only [hb',hpℓ]
  have hw := traceWidth_rest ha'' hi hl hℓ hlt (reflectAbove_ge s b) hbl
  rw [hb'] at hw
  have he' : (∫ x in Ioo a b, W x) = ∫ y in Ioo (reflectAbove s b) t, traceWidth (flipOuter f) y := by
    rw [show t = reflectAbove s a from (reflectAbove_twice ht).symm]
    exact reflectAbove_integral hsa hsb (traceWidth_mono ha'').measurable
  rw [he',show ((b:ℝ)-a)*(K*p) = K*p*(h-p) by unfold h; rw [hb,ha']; ring] at hh
  exact hh.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hw hp) _)

#print axioms tail_product_refined
end Colouring.Continuum
