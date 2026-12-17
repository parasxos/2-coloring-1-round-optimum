module

public import Mathlib

@[expose] public section


/-! A14. Completing the square at the shorter cutoff.
All lengths are in the original scale. -/
noncomputable section
namespace Colouring.Continuum.Large

variable {U d h p b S : ℝ}

private lemma central_bound (hd : 0 ≤ d) (hu : 3*d ≤ U) (hp : d ≤ p) :
    -p*(p-0.75*U)^2-0.4*p^2*d+(U-1.64*p)*d^2 ≤ 0 := by
  have hp₀ := hd.trans hp
  have he := mul_nonneg (mul_nonneg hp₀ hd) (sub_nonneg.mpr hp)
  rcases le_total U (2.04*p) with hw|hw
  · linarith only [he,mul_nonneg hp₀ (sq_nonneg (p-0.75*U)),
      mul_nonneg (sub_nonneg.mpr hw) (sq_nonneg d)]
  have hs : (U-2.04*p)*d ≤ (p-0.75*U)^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hu),
      sq_nonneg (p-0.41*U),sq_nonneg U]
  linarith only [he,mul_le_mul_of_nonneg_left hs hp₀,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hw) hd) (sub_nonneg.mpr hp)]

private lemma shift_bound (hd : 0 ≤ d) (hu : 3*d ≤ U) (hp : d ≤ p) (hp' : p < U)
    (hh : U/8+2*d/5 ≤ h) :
    (U-p)*(p+d)^2 ≤ 4*(U-p+h)*p*h := by
  have hx : 0 ≤ U-p+h+(U/8+2*d/5) := by linarith only [hd,hu,hp',hh]
  linarith only [central_bound hd hu hp,
    mul_nonneg (mul_nonneg (hd.trans hp) hx) (sub_nonneg.mpr hh)]

lemma band_height (hd : 0 ≤ d) (hu : 3*d ≤ U) (hh : d ≤ h)
    (hh' : U/8+2*d/5 ≤ h) (h₀ : 0 ≤ b) (hp : 0 ≤ p) (hp' : p < U)
    (hs : 0 < S)
    (he : S ≤ b*((U-p)*(d-b)-p*h)+(U-p+h)*p*max (b-h) 0) :
    0 < b ∧ b < h ∧ S ≤ b*((U-p)*(d-b)-p*h) := by
  have hb : b < h := by
    by_contra! hne
    rw [max_eq_left (sub_nonneg.mpr hne)] at he
    have hi := sub_nonneg.mpr hp'.le
    rcases le_total p d with h'|h'
    · have h₁ : 0 ≤ b+h-d-p := by linarith only [h',hh,hne]
      have h₂ : h*((U-p)*(d-h)-p*h) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hd.trans hh) (sub_nonpos.mpr
          ((mul_nonpos_of_nonneg_of_nonpos hi (sub_nonpos.mpr hh)).trans
            (mul_nonneg hp (hd.trans hh))))
      linarith only [he,hs,h₂,mul_nonneg (mul_nonneg hi (sub_nonneg.mpr hne)) h₁]
    linarith only [he,hs,shift_bound hd hu h' hp' hh',mul_nonneg hi (sq_nonneg (2*b-p-d))]
  rw [max_eq_right (sub_nonpos.mpr hb.le),mul_zero,add_zero] at he
  exact ⟨by
    by_contra! hb'
    rw [le_antisymm hb' h₀,zero_mul] at he
    exact hs.not_ge he,hb,he⟩

#print axioms band_height
end Colouring.Continuum.Large
