module

public import UnequalCharges

@[expose] public section


open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Intermediate
open Colouring.Tree Removal
open Collapse (n Y byOut)
variable {f : Rule} {τ : ℝ} {w t : I}

def active (f : Rule) (t w : I) := ∫ p in traceStrip f w, H₀ f t p + Y f p - 2*(t:ℝ)

lemma outer_bound (hf : Measurable f) (ha : Alternating f) (t w : I) :
    (∫ p in arm w, H₀ f t p + Y f p) ≤
      (w:ℝ)*(1-(w:ℝ))*t + active f t w + volume.real (traceStrip f w) * t := by
  let S := traceStrip f w
  let X (p : I × I) := H₀ f t p + Y f p
  let G (p : I × I) := X p - (t:ℝ)
  have hi : Integrable X volume := (H_int hf t).add (byOut hf).int
  have hg : Integrable G volume := hi.sub (integrable_const _)
  have hm := strip_meas ha w
  have h : (∫ p in arm w, X p) ≤ ∫ p in arm w, (t:ℝ) + S.indicator G p := by
    refine setIntegral_mono_on hi.integrableOn
      ((integrable_const (t:ℝ)).add (hg.indicator hm)).integrableOn
      (measurableSet_Iic.prod measurableSet_Ioi) ?_
    intro p hp
    by_cases hz : p ∈ S
    · rw [indicator_of_mem hz]
      unfold G
      linarith
    have hu : upperTrace f p.1 < p.2 := lt_of_not_ge (fun e => hz ⟨hp.1,hp.2,e⟩)
    have he : Y f p = 0 := after_zero_above ha hu 0
    unfold X
    rw [indicator_of_notMem hz,add_zero,he,add_zero]
    exact H_upper hf t p
  have he : arm w ∩ S = S := inter_eq_right.mpr (fun _ hp => ⟨hp.1,hp.2.1⟩)
  have hs : volume.real (arm w) = (w:ℝ)*(1-(w:ℝ)) := by rw [arm,vprod,int_len,tail_len]
  have hu : (∫ p in S, G p) = active f t w + volume.real S * t := by
    have eq (p : I × I) : G p = (X p - 2*(t:ℝ)) + (t:ℝ) := by unfold G; ring
    simp_rw [eq]
    erw [integral_add (hi.sub (integrable_const _)).integrableOn (integrable_const _),
      setIntegral_const,smul_eq_mul]
    rfl
  erw [integral_add (integrable_const _) (hg.indicator hm).integrableOn,
    setIntegral_const,smul_eq_mul,hs,setIntegral_indicator hm,he,hu] at h
  rw [← add_assoc] at h
  exact h

lemma strip_value (ha : Alternating f) (hw : w ≤ lowerCut f) :
    volume.real (traceStrip f w) = Removal.total f 1 w - (w:ℝ)^2 := by
  have hm := strip_meas ha w
  have eq : volume.real (traceStrip f w) =
      ∫ x in Iic w, margin f 1 x - (w:ℝ) := by
    erw [← integral_indicator_one hm,Measure.volume_eq_prod,
      integral_prod _ ((integrable_const (1:ℝ)).indicator hm),← integral_indicator measurableSet_Iic]
    apply integral_congr_ae
    filter_upwards [volume.ae_ne (0:I)] with x hx
    by_cases h : x ≤ w
    · have he : (fun y => (traceStrip f w).indicator (1:I × I → ℝ) (x,y)) =
          (Ioc w (upperTrace f x)).indicator (1:I → ℝ) := by
        funext y
        simp [traceStrip,indicator,h]
      erw [he,integral_indicator_one measurableSet_Ioc,len (hw.trans
        (lowerCut_le_upperTrace f (lt_of_le_of_ne x.2.1 hx.symm))),
        indicator_of_mem (show x ∈ Iic w from h),margin]
      ring
    rw [indicator_of_notMem (show x ∉ Iic w from h)]
    exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun _ =>
      indicator_of_notMem (show (x,_) ∉ traceStrip f w from fun e => h e.1) _)
  rw [eq,integral_sub (margin_int ha 1).integrableOn (integrable_const _),
    setIntegral_const,smul_eq_mul,int_len,pow_two,Removal.total]

theorem three_trials (hf : Measurable f) (ha : Alternating f) (ho : Optimal (2-2*(1:ℝ)) f)
    (ht : t ≤ w) :
    let δ := (w:ℝ)-t
    (w:ℝ)*t - Removal.total (flipOuter f) 1 t * Removal.total f 1 w +
      δ*((t:ℝ)+δ*(1-(w:ℝ))-(1-(w:ℝ))*t*w-cubic f t w -
      active f t w - volume.real (traceStrip f w) * t) + δ*(∫ x in Ioc t w, surplus f 1 w x)
      ≤ ∫ p in block w, Removal.payoff f 1 p := by
  have he := cost_split hf ht
  have hh := outer_bound hf ha t w
  have hv := mul_le_mul_of_nonneg_left (show
      (∫ y in Iic t, allCost f y) + (∫ y in Ioc t w, highCost f w y) ≤
      cubic f t w + ((w:ℝ)*(1-(w:ℝ))*t + active f t w + volume.real (traceStrip f w) * t)
      from he.trans_le (add_le_add le_rfl hh)) (show 0 ≤ (w:ℝ)-t from sub_nonneg.mpr ht)
  rw [three (payoff_int hf 1) ht]
  dsimp only
  linarith only [hv,f_row hf ha ho t w,s_row hf ho ht,t_row hf ho ht]

end Colouring.Continuum.Intermediate
#print axioms Colouring.Continuum.Intermediate.three_trials
