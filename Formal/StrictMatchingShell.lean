module

public import Mathlib

@[expose] public section

/-!
Scalar shell comparisons in section 1 of alt-matching at 58fe40c.
All lengths in this file are measured in units of K. In particular
the shell coefficient in the second integrand is 1-d.
-/
namespace Colouring.Matching
noncomputable section

def cubic (d i : ℝ) : ℝ := i * ((1+d-i)^2 / 4 - d*(1-d))

private theorem majorant {d i : ℝ} (hi : i ≤ d) :
    4*cubic d i ≤ i*(1-2*d+5*d^2-(2+d)*i) := by
  unfold cubic
  linarith only [mul_nonneg (sq_nonneg i) (sub_nonneg.mpr hi)]

theorem small_cubic {d i : ℝ} (hd : d ≤ 0.30) (hi : 0 ≤ i) (hi' : i ≤ d) :
    cubic d i ≤ 0.021 := by
  let f := fun x : ℝ => i*(1-2*x+5*x^2-(2+x)*i)
  have a : f i ≤ 2/27 := by
    unfold f
    linarith only [mul_nonneg (show 0 ≤ 2/3-i by linarith) (sq_nonneg (i-1/6))]
  have b : f 0.30 ≤ 0.084 := by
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
  have h : 4*cubic d i ≤ f d := majorant hi'
  rcases dom with h'|h' <;> linarith only [h,h',a,b]

theorem large_cubic {d i : ℝ} (hd : 0.30 ≤ d) (hd' : d ≤ 0.83)
    (hi : 0 ≤ i) (hi' : i ≤ d) : cubic d i ≤ d^2/4 := by
  have hp : 0 < d := by linarith
  let s := i/d
  have hs : 0 ≤ s := div_nonneg hi hp.le
  have hs' : s ≤ 1 := (div_le_one hp).mpr hi'
  have ei : i = d*s := by unfold s; field_simp
  let f := fun x : ℝ => s*(1-2*x+5*x^2-(2+x)*x*s)-x
  have a : f 0.30 ≤ 0 := by
    unfold f
    linarith only [sq_nonneg (2*(2+0.30)*0.30*s-(1-2*0.30+5*0.30^2))]
  have b : f 0.83 ≤ 0 := by
    unfold f
    linarith only [sq_nonneg (2*(2+0.83)*0.83*s-(1-2*0.83+5*0.83^2))]
  have h : f d ≤ 0 := by
    have e : 0 ≤ (d-0.30)*(0.83-d)*s*(5-s) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hs) (by linarith)
    have h₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hd') a
    have h₂ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hd) b
    unfold f at h₁ h₂ ⊢
    linarith only [h₁,h₂,e]
  have u := majorant hi'
  have v := mul_nonpos_of_nonneg_of_nonpos hp.le h
  unfold f at v
  rw [ei] at u ⊢
  linarith only [u,v]

def L (d : ℝ) := (d+1/4) / (2+4*d)
def C (d : ℝ) := L d + (L d)^2/2

/-- Last-position contribution from large-flat (4), after the price shift. -/
theorem integrand {d r l q T : ℝ} (hd : 0 ≤ d) (hr : r ≤ d*(1-d)) :
    (q-l-d)*T + d*max (T-(1-d)) 0 + min r (d*T) ≤ (q-l)*T := by
  rcases le_total T (1-d) with h|h
  · rw [max_eq_right (by linarith : T-(1-d) ≤ 0)]
    linarith only [min_le_right r (d*T)]
  · rw [max_eq_left (by linarith : 0 ≤ T-(1-d))]
    linarith only [min_le_left r (d*T),hr]

theorem shell_square {d l p σ : ℝ} (hd : 0 ≤ d) (hl : L d ≤ l) (hp : 0 ≤ p)
    (hs : 4*σ-d^2 ≤ -4*l^2-d^2 + (1-p)*(4*l*d+(1+d-2*l-(1-p))^2)) :
    σ ≤ d^2/4 := by
  have h := (div_le_iff₀ (by positivity : 0 < 2+4*d)).mp hl
  have e := mul_nonpos_of_nonneg_of_nonpos hp
    (show d+1/4-(2+4*d)*l-(p-1/2+d-2*l)^2 ≤ 0 by linarith [sq_nonneg (p-1/2+d-2*l)])
  linarith only [e,hs]

/-- Comparison from the two chords. β may lie on either side of l. -/
theorem chord_cap {d l p β σ : ℝ} (hd : 0 ≤ d) (hl : L d ≤ l) (hp : 0 ≤ p)
    (hp' : p ≤ 1) (hb : 0 ≤ β)
    (h : σ ≤ β*((1-p)*(d-β)-p*l) +
      (1-p+l)*p*max (β-l) 0) : σ ≤ d^2/4 := by
  rcases le_total β l with hβ|hβ
  · rw [max_eq_right (by linarith : β-l ≤ 0)] at h
    linarith only [h, mul_nonneg (sub_nonneg.mpr hp') (sq_nonneg (2*β-d)),
      mul_nonneg hp (sq_nonneg d), mul_nonneg (mul_nonneg hb hp) (hb.trans hβ)]
  · rw [max_eq_left (by linarith : 0 ≤ β-l)] at h
    apply shell_square hd hl hp
    linarith only [h,mul_nonneg (sub_nonneg.mpr hp') (sq_nonneg (2*(β-l)-(1+d-2*l-(1-p))))]

#print axioms small_cubic
#print axioms large_cubic
#print axioms chord_cap
end
end Colouring.Matching
