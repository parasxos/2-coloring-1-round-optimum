module

public import UnequalRows

@[expose] public section


open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Intermediate
open Colouring.Tree Removal
variable {f : Rule} {τ : ℝ} {w t : I}

lemma split_low {g : I → ℝ} (hg : Integrable g volume) (ht : t ≤ w) :
    (∫ x in Iic t, g x) + (∫ x in Ioc t w, g x) = ∫ x in Iic w, g x := by
  have hd : Disjoint (Iic t) (Ioc t w) := disjoint_left.mpr fun _ h h' => h'.1.not_ge h
  have he : Iic t ∪ Ioc t w = Iic w := by
    ext x
    simp only [mem_union,mem_Iic,mem_Ioc]
    grind
  rw [← setIntegral_union hd measurableSet_Ioc hg.integrableOn hg.integrableOn,he]

lemma three {g : I × I → ℝ} (hg : Integrable g volume) (ht : t ≤ w) :
    (∫ p in block w, g p) =
      (∫ p in Iic t ×ˢ Iic w, g p) + (∫ p in Ioc t w ×ˢ Iic t, g p) +
      (∫ p in Ioc t w ×ˢ Ioc t w, g p) := by
  let A := Iic t ×ˢ Iic w
  let B := Ioc t w ×ˢ Iic t
  let C := Ioc t w ×ˢ Ioc t w
  have h₁ : Disjoint A B := disjoint_left.mpr fun _ h h' => h'.1.1.not_ge h.1
  have h₂ : Disjoint (A ∪ B) C := by
    apply disjoint_left.mpr
    rintro p (h|h) h'
    · exact h'.1.1.not_ge h.1
    · exact h'.2.1.not_ge h.2
  have he : A ∪ B ∪ C = block w := by
    ext p
    simp only [A,B,C,block,mem_prod,mem_union,mem_Iic,mem_Ioc]
    grind
  rw [← he,setIntegral_union h₂ (measurableSet_Ioc.prod measurableSet_Ioc) hg.integrableOn hg.integrableOn,
    setIntegral_union h₁ (measurableSet_Ioc.prod measurableSet_Iic) hg.integrableOn hg.integrableOn]

lemma fst_integral {g : I → ℝ} (_hg : Integrable g volume) (S T : Set I) :
    (∫ p : I × I in S ×ˢ T, g p.1) = volume.real T * ∫ x in S, g x := by
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,integral_fun_fst,smul_eq_mul]
  simp [measureReal_def]

lemma snd_integral {g : I → ℝ} (_hg : Integrable g volume) (S T : Set I) :
    (∫ p : I × I in S ×ˢ T, g p.2) = volume.real S * ∫ x in T, g x := by
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,integral_fun_snd,smul_eq_mul]
  simp [measureReal_def]

lemma f_row (hf : Measurable f) (ha : Alternating f) (ho : Optimal (2-2*τ) f) (t w : I) :
    (w:ℝ)*t*τ^2 - Removal.total (flipOuter f) τ t * Removal.total f τ w ≤
      ∫ p in Iic t ×ˢ Iic w, Removal.payoff f τ p := by
  have hl := margin_int (flipOuter_alt ha) τ
  have hr := margin_int ha τ
  have hi : Integrable (fun p : I × I => margin (flipOuter f) τ p.1 * margin f τ p.2) volume :=
    hl.mul_prod hr
  have h := integral_mono_ae
    ((integrable_const (τ^2)).sub hi).integrableOn
    ((payoff_int hf τ).integrableOn (s := Iic t ×ˢ Iic w))
    (ae_restrict_of_ae (payoff_free hf ha ho))
  have he : (∫ p in Iic t ×ˢ Iic w, margin (flipOuter f) τ p.1 * margin f τ p.2) =
      Removal.total (flipOuter f) τ t * Removal.total f τ w := by
    rw [Measure.volume_eq_prod,← Measure.prod_restrict,Removal.total,Removal.total,integral_prod_mul]
  erw [integral_sub (integrable_const _) hi.integrableOn,he,
    setIntegral_const,smul_eq_mul,vprod,int_len,int_len] at h
  rw [mul_comm (w:ℝ)]; exact h

lemma s_row (hf : Measurable f) (ho : Optimal (2-2*τ) f) (ht : t ≤ w) :
    ((w:ℝ)-t)*t*τ - ((w:ℝ)-t)*(∫ y in Iic t, allCost f y) ≤
      ∫ p in Ioc t w ×ˢ Iic t, Removal.payoff f τ p := by
  have hi : Integrable (fun p : I × I => allCost f p.2) volume := (allCost_int hf).comp_snd volume
  have h := integral_mono_ae ((integrable_const τ).sub hi).integrableOn
    ((payoff_int hf τ).integrableOn (s := Ioc t w ×ˢ Iic t))
    (ae_restrict_of_ae (second hf ho))
  erw [integral_sub (integrable_const _) hi.integrableOn,snd_integral (allCost_int hf),
    setIntegral_const,smul_eq_mul,vprod,int_len,len ht] at h
  exact h

lemma t_row (hf : Measurable f) (ho : Optimal (2-2*τ) f) (ht : t ≤ w) :
    ((w:ℝ)-t)*((w:ℝ)-t)*(τ*(1-(w:ℝ))) -
      ((w:ℝ)-t)*(∫ y in Ioc t w, highCost f w y) + ((w:ℝ)-t)*(∫ x in Ioc t w, surplus f τ w x) ≤
      ∫ p in Ioc t w ×ˢ Ioc t w, Removal.payoff f τ p := by
  have hi : Integrable (fun p : I × I => highCost f w p.2) volume :=
    (highCost_int hf w).comp_snd volume
  have hj : Integrable (fun p : I × I => surplus f τ w p.1) volume :=
    (surplus_int hf τ w).comp_fst volume
  have hc := integrable_const (μ := (volume : Measure (I × I))) (τ*(1-(w:ℝ)))
  have h := integral_mono_ae (((hc.sub hi).add hj).integrableOn)
    ((payoff_int hf τ).integrableOn (s := Ioc t w ×ˢ Ioc t w))
    (ae_restrict_of_ae (third hf ho w))
  erw [integral_add (hc.sub hi).integrableOn hj.integrableOn,integral_sub hc.integrableOn hi.integrableOn,
    snd_integral (highCost_int hf w),fst_integral (surplus_int hf τ w),
    setIntegral_const,smul_eq_mul,vprod,len ht] at h
  exact h

end Colouring.Continuum.Intermediate
