module

public import StrictBudget

@[expose] public section


/-! E06. The clipped comparison gives the shared area budget when
the upper plateau is null. No division by the clipped mass is used. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Intermediate
open ZPlateau
variable {f : Rule} {k : ℝ}

lemma raw_lower (h : Selected f) (hk : Sharp.BinaryMinimum gamma k) :
    (t f-T₀ f/u f)*(area f-overflow f-u f*(q f-t f))+t f*T₀ f-H f ≤ G₀ f k := by
  have hp := clipped_product h
  have ha := attained h hk
  rw [h.area_identity,scale] at ha
  have hu := upos h
  apply le_of_mul_le_mul_left _ hu
  rw [mul_sub,mul_add,← mul_assoc (u f) (t f-T₀ f/u f),
    mul_sub (u f) (t f),mul_div_cancel₀ _ hu.ne']
  unfold T₀ G₀
  linarith only [hp,mul_le_mul_of_nonneg_left ha hu.le]

private lemma null_small {T t u G : ℝ}
    (ht : 0.29<t) (hu : 0.254<u) (hG : G<0.00168) (hp : 0 ≤ T)
    (h₁ : t*T ≤ G) (h₂ : (2*t-T/u)*T ≤ G) :
    T < 0.0031 ∧ T/u < 0.013 := by
  have h₃ : T < 0.006 := by linarith [mul_nonneg (sub_nonneg.mpr ht.le) hp]
  have h₄ : T/u < 0.024 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have h₅ : T < 0.0031 := by
    linarith only [mul_nonneg (show 0 ≤ 2*t-T/u-0.556 by linarith) hp,h₂,hG]
  exact ⟨h₅,(div_lt_iff₀ (by linarith)).mpr (by linarith)⟩

private lemma null_bound {D T t u W O G : ℝ} (_hd : 0 ≤ D) (hd' : D < 0.02)
    (ht : 0.29 < t) (hu : 0.254 < u) (hp : 0 ≤ T) (h₁ : T < 0.0031)
    (h₂ : T/u < 0.013) (hl : (2*t-T/u)*T ≤ G)
    (ho : O*u^2 ≤ (T+u*D)*T) (hw : W = T+O+D*(T/t)) :
    0.87*t*(W+T) ≤ G := by
  have ht' : 0<t := by linarith
  have hu' : 0<u := by linarith
  have a : T + u*D ≤ 0.13*u^2 := by
    linarith only [h₁,hu,mul_le_mul_of_nonneg_left hd'.le hu'.le,
      mul_nonneg (sub_nonneg.mpr hu.le) hu'.le]
  have b : O ≤ 0.13*T := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hu')
    linarith only [ho,mul_le_mul_of_nonneg_right a hp]
  have r : D*(T/t) ≤ 0.07*T := by
    rw [← mul_div_assoc,div_le_iff₀ ht']
    linarith only [mul_nonneg (show 0 ≤ 0.07*t-D by linarith) hp]
  have e : W+T ≤ 2.2*T := by linarith only [hw,b,r]
  linarith only [mul_le_mul_of_nonneg_left e ht'.le,hl,
    mul_nonneg (show 0 ≤ 0.086*t-T/u by linarith) hp]

theorem null_budget (h : Selected f) (hk : Sharp.BinaryMinimum gamma k) (hd : t f < q f)
    (hn : volume {p | threshold f p = 1} = 0) : Budget f k := by
  have e := h.null_balance hn
  change q f*(1-q f)-area f = t f*(1-t f)-area (flipOuter f) at e
  have he : area f = area (flipOuter f)+u f*(q f-t f) := by unfold u; linarith only [e]
  have hh := (h.null_top hn).1
  have hp : 0 ≤ T₀ f := (clipped_nonneg h).2
  have ht := tpos h
  have h₁ : t f*T₀ f ≤ G₀ f k := by
    have hl := attained h hk
    rw [h.area_identity,scale,hh,he] at hl
    unfold G₀ T₀
    linarith only [hl,clipped_upper h]
  have r := range_of h hk hd ((mul_nonneg ht.le hp).trans h₁)
  have h₂ : (2*t f-T₀ f/u f)*T₀ f ≤ G₀ f k := by
    have hl := raw_lower h hk
    rw [hh,show area f-overflow f-u f*(q f-t f) = T₀ f by unfold T₀; rw [he]; ring] at hl
    linarith only [hl]
  obtain ⟨hs,hv⟩ := null_small r.low r.room r.ceiling hp h₁ h₂
  have hw : W₀ f = T₀ f+overflow f+(q f-t f)*(T₀ f/t f) := by
    unfold W₀
    rw [he]
    unfold T₀
    ring
  have hω : overflow f * (u f)^2 ≤ (T₀ f+u f*(q f-t f))*T₀ f := by
    rw [show T₀ f+u f*(q f-t f) = area f-overflow f by unfold T₀; rw [he]; ring]
    exact clipped_overflow h
  refine ⟨h,hk,hd,?_,null_bound (sub_nonneg.mpr hd.le) r.gap r.low r.room hp hs hv h₂ hω hw,?_⟩
  · rw [hw]
    exact add_nonneg (add_nonneg hp (overflow_pos _))
      (mul_nonneg (sub_nonneg.mpr hd.le) (div_nonneg hp ht.le))
  · rw [hh]
    have hm : T₀ f/t f < 0.011 := (div_lt_iff₀ ht).mpr (by linarith only [hs,r.low])
    exact div_nonneg (sq_nonneg _) (by linarith only [r.room,hm])

#print axioms raw_lower
#print axioms null_budget
end Colouring.Continuum.Intermediate
