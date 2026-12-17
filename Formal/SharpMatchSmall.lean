module

public import SharpLargeScale

@[expose] public section


/-! K09. The absolute shell estimate with the small-gap cubic retained. -/
noncomputable section
namespace Colouring.Continuum.Large
open Matching

def GH (d:ℝ) := max (G d) ((1-d)^3/27)

private theorem tiny_gh {d x y z : ℝ} (hd : d≤0.30) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : x+y+z ≤ 1-d) : x*y*z ≤ (1-d)^3/27 := by
  rcases le_total z 0 with hz|hz
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx hy) hz).trans (div_nonneg (pow_nonneg (by linarith only [hd]) 3) (by norm_num))
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ x+y+z) hs 3
  linarith only [h,mul_nonneg (sq_nonneg (x-y)) hz,
    mul_nonneg (sq_nonneg (x+y-2*z)) (show 0 ≤ 4*(x+y)+z by positivity)]

set_option maxHeartbeats 600000 in
theorem small_bound {s d h p β : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 0.30) (hh : 0 ≤ h)
    (hp : 0 ≤ p) (hp' : p ≤ 1+h) (hb : 0 ≤ β) (hb' : β ≤ 1+h)
    (hs : 0 < s → s ≤ -(1+h-p)*β+firstPrice d h (1+h-β) (1+h-p)*β+
      lastPrice 1 d h p β*(1+h-p)) : s ≤ GH d := by
  have hi₀ : G d≤GH d:=le_max_left ..
  have hi₁:(1-d)^3/27≤GH d:=le_max_right ..
  rcases le_or_gt s 0 with h'|h'
  · exact h'.trans (((by norm_num : (0:ℝ) ≤ 0.0197).trans (le_max_left _ _)).trans hi₀)
  have hd0 : 0 ≤ d := by linarith
  have hy : lastPrice 1 d h p β ≤ p*max (β-h) 0 := by
    refine max_le ?_ (mul_nonneg hp (le_max_right _ _))
    have hu : max (p-(1-d)) 0 ≤ p := max_le (by linarith) hp
    linarith only [mul_le_mul_of_nonneg_left hu hd0,
      mul_le_mul_of_nonneg_left (le_max_left (β-h) 0) hp]
  obtain ⟨hp₁,he⟩ := positive_corner hh hp hp' hb hb' hy (hs h') h'
  unfold lastPrice at he
  rcases le_total (p*(β-h-d)+d*max (p-(1-d)) 0) 0 with h₀|h₀
  · rw [max_eq_right h₀] at he
    apply le_trans _ ((le_max_right (0.0197:ℝ) (d^2/4)).trans hi₀)
    linarith only [he,mul_nonneg (sub_nonneg.mpr hp₁.le) (sq_nonneg (2*β-d)),
      mul_nonneg hp (sq_nonneg d), mul_nonneg (mul_nonneg hb hp) hh]
  rw [max_eq_left h₀] at he
  rcases le_total p (1-d) with h₁|h₁
  · by_cases hp0 : p=0
    · rw [hp0,max_eq_right (by linarith : 0-(1-d) ≤ 0)] at he
      apply le_trans _ ((le_max_right (0.0197:ℝ) (d^2/4)).trans hi₀)
      linarith only [he,sq_nonneg (2*β-d)]
    rw [max_eq_right (by linarith : p-(1-d) ≤ 0)] at h₀ he
    have hb0 : 0 ≤ β-h-d := nonneg_of_mul_nonneg_right
      (show 0 ≤ p*(β-h-d) by linarith only [h₀]) (lt_of_le_of_ne hp (Ne.symm hp0))
    have ht := tiny_gh (d:=d) hd' (sub_nonneg.mpr hp₁.le) hb0
      (z:=1-(1+h-p)-β) (by linarith only [hh,hd])
    apply le_trans _ hi₁
    linarith only [he,ht,mul_nonneg hh (add_nonneg hh hd0)]
  rw [max_eq_left (by linarith : 0 ≤ p-(1-d))] at he
  have hi := sub_nonneg.mpr hp₁.le
  have hi' : 1-p ≤ d := by linarith
  have hc : s ≤ cubic d (1-p) := by
    unfold cubic
    linarith only [he,
      mul_nonneg hi (sq_nonneg ((β-h)-(1+d-2*h-(1-p))/2)),
      mul_nonneg hp (add_nonneg (mul_nonneg hi hh) (sq_nonneg h)),
      mul_nonneg (mul_nonneg hd0 (show 0 ≤ 1-d by linarith)) hh]
  exact hc.trans (((fine_cubic hd' hi hi').trans (le_max_left _ _)).trans hi₀)

lemma scale_small {u d h p b s:ℝ} (hu:0<u) (hd : 0 ≤ d/u) (hd' : d/u ≤ 0.30) (hh : 0 ≤ h)
    (hp : 0 ≤ p) (hp' : p ≤ u+h) (hb : 0 ≤ b) (hb' : b ≤ u+h)
    (hs : 0 < s → s ≤ -u*(u+h-p)*b+firstPrice d h (u+h-b) (u+h-p)*b+
      lastPrice u d h p b*(u+h-p)) : s ≤ u^3*GH (d/u) := by
  rw [scale_last hu] at hs
  have he := small_bound hd hd' (div_nonneg hh hu.le) (div_nonneg hp hu.le)
    (unscale hu hp') (div_nonneg hb hu.le) (unscale hu hb') (scale_corner hu hs)
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < u^3)).mp he

#print axioms scale_small
end Colouring.Continuum.Large
