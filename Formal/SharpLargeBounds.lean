module

public import SharpLargeChord

@[expose] public section


/-! A12. Normalized shell bounds for heights in the one-flat branch.
This sharpens the small-d cubic to the constant of alt-large §2. -/
noncomputable section
namespace Colouring.Continuum.Large
open Matching

def G (d : ℝ) := max (0.0197:ℝ) (d^2/4)

theorem fine_cubic {d i : ℝ} (hd : d ≤ 0.30) (hi : 0 ≤ i) (hi' : i ≤ d) :
    cubic d i ≤ 0.0197 := by
  let f := fun x : ℝ => i*(1-2*x+5*x^2-(2+x)*i)
  have a : f i ≤ 2/27 := by
    unfold f
    linarith only [mul_nonneg (show 0 ≤ 2/3-i by linarith) (sq_nonneg (i-1/6))]
  have b : f 0.30 ≤ 0.0788 := by
    unfold f
    linarith only [sq_nonneg (i-0.85/4.60)]
  have dom : f d ≤ f i ∨ f d ≤ f 0.30 := by
    by_cases h : 0 ≤ 5*d+4*i-2
    · right
      unfold f
      linarith only [mul_nonneg (mul_nonneg hi (sub_nonneg.mpr hd))
        (show 0 ≤ 5*(0.30+d)-i-2 by linarith)]
    · left
      unfold f
      linarith only [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hi (sub_nonneg.mpr hi')) (le_of_not_ge h)]
  have h : 4*cubic d i ≤ f d := by
    unfold cubic f
    linarith only [mul_nonneg (sq_nonneg i) (sub_nonneg.mpr hi')]
  rcases dom with h'|h' <;> linarith only [h,h',a,b]

private theorem tiny {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : x+y+z ≤ 0.81) : x*y*z ≤ 0.0197 := by
  rcases le_total z 0 with hz|hz
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx hy) hz).trans (by norm_num)
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ x+y+z) hs 3
  linarith only [h,mul_nonneg (sq_nonneg (x-y)) hz,
    mul_nonneg (sq_nonneg (x+y-2*z)) (show 0 ≤ 4*(x+y)+z by positivity)]

theorem positive_corner {s d h p β Y : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (hp' : p ≤ 1+h)
    (hb : 0 ≤ β) (hb' : β ≤ 1+h) (hy : Y ≤ p*max (β-h) 0)
    (hs : s ≤ -(1+h-p)*β+firstPrice d h (1+h-β) (1+h-p)*β+Y*(1+h-p))
    (hpos : 0 < s) :
    p < 1 ∧ s ≤ β*((1-p)*(d-β)-p*h)+(1-p+h)*Y := by
  unfold firstPrice at hs
  have hp₁ : p < 1 := by
    by_contra! hne
    rw [max_eq_right (by linarith : 1+h-p-h ≤ 0)] at hs
    have hu : Y ≤ β := by
      refine hy.trans ?_
      rcases le_total β h with h'|h'
      · rw [max_eq_right (by linarith : β-h ≤ 0),mul_zero]; exact hb
      rw [max_eq_left (by linarith : 0 ≤ β-h)]
      linarith only [mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr h'),
        mul_nonneg hh (sub_nonneg.mpr hb')]
    linarith only [hpos,hs,mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hp')]
  rw [max_eq_left (by linarith : 0 ≤ 1+h-p-h)] at hs
  exact ⟨hp₁, by linarith only [hs]⟩

set_option maxHeartbeats 600000 in
theorem absolute_bound {s d h p β : ℝ} (hd : 0.19 ≤ d) (hd' : d ≤ 0.813) (hh : 0 ≤ h)
    (hp : 0 ≤ p) (hp' : p ≤ 1+h) (hb : 0 ≤ β) (hb' : β ≤ 1+h)
    (hs : 0 < s → s ≤ -(1+h-p)*β+firstPrice d h (1+h-β) (1+h-p)*β+
      lastPrice 1 d h p β*(1+h-p)) : s ≤ G d := by
  rcases le_or_gt s 0 with h'|h'
  · exact h'.trans ((by norm_num : (0:ℝ) ≤ 0.0197).trans (le_max_left _ _))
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
    apply le_trans _ (le_max_right (0.0197:ℝ) (d^2/4))
    linarith only [he,mul_nonneg (sub_nonneg.mpr hp₁.le) (sq_nonneg (2*β-d)),
      mul_nonneg hp (sq_nonneg d), mul_nonneg (mul_nonneg hb hp) hh]
  rw [max_eq_left h₀] at he
  rcases le_total p (1-d) with h₁|h₁
  · by_cases hp0 : p=0
    · rw [hp0,max_eq_right (by linarith : 0-(1-d) ≤ 0)] at he
      apply le_trans _ (le_max_right (0.0197:ℝ) (d^2/4))
      linarith only [he,sq_nonneg (2*β-d)]
    rw [max_eq_right (by linarith : p-(1-d) ≤ 0)] at h₀ he
    have hb0 : 0 ≤ β-h-d := nonneg_of_mul_nonneg_right
      (show 0 ≤ p*(β-h-d) by linarith only [h₀]) (lt_of_le_of_ne hp (Ne.symm hp0))
    have ht := tiny (sub_nonneg.mpr hp₁.le) hb0
      (z:=1-(1+h-p)-β) (by linarith only [hh,hd])
    apply le_trans _ (le_max_left (0.0197:ℝ) (d^2/4))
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
  rcases le_total d 0.30 with h₂|h₂
  · exact hc.trans ((fine_cubic h₂ hi hi').trans (le_max_left _ _))
  exact hc.trans ((large_cubic h₂ (by linarith) hi hi').trans (le_max_right _ _))

theorem capped_bound {s d h p β : ℝ} (hd : 0 ≤ d) (hh : 0 ≤ h)
    (hp : 0 ≤ p) (hp' : p ≤ 1+h) (hb : 0 ≤ β) (hb' : β ≤ 1+h)
    (hs : 0 < s → s ≤ -(1+h-p)*β+firstPrice d h (1+h-β) (1+h-p)*β+
      p*max (β-h) 0*(1+h-p)) (hl : L d ≤ h) : s ≤ d^2/4 := by
  rcases le_or_gt s 0 with h'|h'
  · exact h'.trans (by positivity)
  obtain ⟨hp₁,he⟩ := positive_corner hh hp hp' hb hb' le_rfl (hs h') h'
  exact chord_cap hd hl hp hp₁.le hb (by linarith only [he])

#print axioms absolute_bound
#print axioms capped_bound
end Colouring.Continuum.Large
