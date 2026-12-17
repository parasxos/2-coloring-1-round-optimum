module

public import SharpLargeFinal

@[expose] public section


/-! A12. Initial-shell arithmetic on the two full projections. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip

variable {f g : Rule} {e X s m l : I} (a : Endpoint f g e X s m)
  (b : FlatLow f (lowerCut (flipOuter f))) (hl : edge g < σ l)

lemma cap_reduce {U d h p b S : ℝ} (hu : 0 < U) (hh : 0 ≤ h)
    (hp : 0 ≤ p) (hp' : p ≤ U+h) (hb : 0 ≤ b) (hb' : b ≤ U+h)
    (he : S ≤ -U*(U+h-p)*b+firstPrice d h (U+h-b) (U+h-p)*b+
      p*max (b-h) 0*(U+h-p)) (hs : 0 < S) :
    p < U ∧ S ≤ b*((U-p)*(d-b)-p*h)+(U-p+h)*p*max (b-h) 0 := by
  unfold firstPrice at he
  have hp₁ : p < U := by
    by_contra! hne
    rw [max_eq_right (by linarith : U+h-p-h ≤ 0)] at he
    have hu' : p*max (b-h) 0 ≤ U*b := by
      rcases le_total b h with h'|h'
      · rw [max_eq_right (by linarith : b-h ≤ 0),mul_zero]; exact mul_nonneg hu.le hb
      rw [max_eq_left (by linarith : 0 ≤ b-h)]
      linarith only [mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr h'),
        mul_nonneg hh (sub_nonneg.mpr hb')]
    linarith only [hs,he,mul_le_mul_of_nonneg_right hu' (sub_nonneg.mpr hp')]
  rw [max_eq_left (by linarith : 0 ≤ U+h-p-h)] at he
  exact ⟨hp₁, by linarith only [he]⟩

private lemma cap_height {U d h p b S : ℝ} (h₀ : 0 ≤ b) (hp : 0 ≤ p) (hp' : p < U) (h2 : d ≤ 2*h)
    (h16 : U^2 ≤ 16*h*d) (hs : 0 < S) (hs' : U*h*(d-h) < S)
    (he : S ≤ b*((U-p)*(d-b)-p*h)+(U-p+h)*p*max (b-h) 0) :
    0 < b ∧ b < h ∧ S ≤ b*((U-p)*(d-b)-p*h) := by
  have hb : b < h := by
    by_contra! hne
    rw [max_eq_left (sub_nonneg.mpr hne)] at he
    have hi := sub_nonneg.mpr hp'.le
    have hj := sub_nonneg.mpr hne
    have ht : (U-p)*p ≤ 4*h*d := by linarith only [h16,sq_nonneg (U-2*p)]
    linarith only [he,hs',mul_nonneg (mul_nonneg hi hj) (sub_nonneg.mpr h2),
      mul_nonneg hi (sq_nonneg (2*(b-h)-p)),mul_le_mul_of_nonneg_right ht hp]
  rw [max_eq_right (sub_nonpos.mpr hb.le),mul_zero,add_zero] at he
  exact ⟨by
    by_contra! hb'
    rw [le_antisymm hb' h₀,zero_mul] at he
    exact hs.not_ge he,hb,he⟩

lemma cap_empty {U d h p b S E : ℝ} (hd : 0 ≤ d) (hk : d < U)
    (hp : U-d ≤ p) (hp' : p < U) (hb : 0 < b) (hb' : b < h)
    (hs : 0 < S) (hs' : U*h*(d-h) < S)
    (he : S ≤ b*((U-p)*(d-b)-p*h)) (ha : p*(h-b) ≤ E) (ha' : E ≤ (U-d)^2) :
    False := by
  have hk' := sub_pos.mpr hk
  have hh := hb.trans hb'
  have hn := pos_of_mul_pos_right (hs.trans_le he) hb.le
  have h₁ : b < d := by
    by_contra! h
    linarith only [hn,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp'.le)
      (sub_nonpos.mpr h),mul_nonneg (hk'.le.trans hp) hh.le]
  have h₂ : h-b ≤ U-d := by
    apply le_of_mul_le_mul_left _ hk'
    rw [← sq]
    exact (mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hb'.le)).trans (ha.trans ha')
  have h₃ : (U-p)*(d-b)-p*h ≤ U*(d-h) := by
    linarith only [mul_le_mul_of_nonneg_left h₂ hd,
      mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr h₁.le),mul_le_mul_of_nonneg_right hp hh.le]
  linarith only [he,hs',mul_le_mul_of_nonneg_left h₃ hb.le,
    mul_le_mul_of_nonneg_right hb'.le (hn.le.trans h₃)]

include a b hl

theorem active_projection {S : ℝ} (he : area f ≤ gap g*(u g-gap g))
    (h2 : gap g ≤ 2*height g l) (h16 : (u g)^2 ≤ 16*height g l*gap g)
    (hs : 0 < S) (hs' : u g*height g l*(gap g-height g l) < S)
    (hS : S ≤ trace g l-baseline f g (σ l)) :
    rows g l < u g ∧ 0 < β g l ∧ β g l < height g l ∧
    S ≤ β g l*((u g-rows g l)*(gap g-β g l)-rows g l*height g l) := by
  have hp := upos a.term.sel
  have hh : 0 ≤ height g l := sub_nonneg.mpr hl.le
  have hr : 0 ≤ rows g l := measureReal_nonneg
  have hr' := (rows_cap _ (core_le a hl)).trans_eq (height_id g l)
  have hv := beta_range a hl
  have hc := hS.trans (active_corner a b hl he (hs.trans_le hS))
  have h₁ : α g l = u g+height g l-rows g l := by rw [α,height_id]
  have h₂ : u g+height g l-β g l = cols g l := by rw [β,height_id,sub_sub_cancel]
  rw [h₁,← h₂] at hc
  obtain ⟨hr₁,hw⟩ := cap_reduce hp hh hr hr' hv.1 hv.2 hc hs
  exact ⟨hr₁,cap_height hv.1 hr hr₁ h2 h16 hs hs' hw⟩

#print axioms active_projection
end Colouring.Continuum.Large
