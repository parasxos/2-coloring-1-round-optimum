module

public import SharpSplitPenalty

@[expose] public section


/-! Quadratic loss bounds used in the two finite trials. -/

noncomputable section
namespace Colouring.Sharp

def lossFactor (L e : ℝ) := L^2/(4*(L-e))

theorem quadratic_loss {L e : ℝ} (h : e < L) (a b : ℝ) :
    L*a*b + e*b^2 ≤ lossFactor L e*(a+b)^2 := by
  rw [lossFactor,div_mul_eq_mul_div,le_div_iff₀ (mul_pos (by norm_num) (sub_pos.mpr h))]
  linarith only [sq_nonneg (L*(a+b) - 2*(L-e)*b)]

theorem basic_loss {a b J₁ J₂ t K X σ : ℝ}
    (hk : 0 < K) (hσ : 0 < σ) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (hj₁ : K*J₁ ≤ a*b) (hj₂ : K*J₂ ≤ X*b) :
    a*b+t*J₁+b/σ*J₂ ≤ (1+t/K)*a*b+X/(K*σ)*b^2 := by
  have h₁ : t*J₁ ≤ t/K*a*b := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hk]
    linarith only [mul_le_mul_of_nonneg_left hj₁ ht]
  have h₂ : b/σ*J₂ ≤ X/(K*σ)*b^2 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hj₂ hb]
  linarith only [h₁,h₂]

theorem shifted_loss {a b K d D E J L₀ L e j : ℝ}
    (hk : 0 < K) (hd : 0 ≤ d) (hD : 0 ≤ D)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hj : 0 ≤ j)
    (he : a+b ≤ E) (hJ : K*J ≤ (a+(K-d)*D)*b)
    (hL : L₀ ≤ L*a*b + e*b^2) :
    L₀+j*(a+b)*(J-D*b) ≤ (L+j*E/K)*a*b + max (e-j*d*D/K) 0*b^2 := by
  have h₁ : j*(a+b)*(J-D*b) ≤ j*E/K*a*b - j*d*D/K*b^2 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hJ (mul_nonneg hj (add_nonneg ha hb)),
      mul_le_mul_of_nonneg_left he (mul_nonneg (mul_nonneg hj ha) hb),
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hj hd) hD) ha) hb]
  linarith only [h₁,hL,mul_le_mul_of_nonneg_right
    (le_max_left (e-j*d*D/K) 0) (sq_nonneg b)]

end Colouring.Sharp

open MeasureTheory Set
open scoped unitInterval
namespace Colouring.Continuum

variable {f : Rule} {τ σ₀ j : ℝ}

def collapseBound (f : Rule) (τ σ₀ : ℝ) :=
  commonArea f*area (flipOuter f) + (lowerCut (flipOuter f):ℝ)*commonPenalty f τ +
    area (flipOuter f)/σ₀*extraPenalty f τ

theorem Onset.trial_loss (o : Onset τ f) (hσ₀ : 0 < σ₀) (hj : 0 ≤ j) :
    let q := (lowerCut f:ℝ)
    let t := (lowerCut (flipOuter f):ℝ)
    let d := 1-τ
    let u := 1-q-t
    let K := u+d
    let D := q-t
    let E := area f+area (flipOuter f)
    let X := min E (u*D)
    let a := commonArea f
    let b := area (flipOuter f)
    let r := a+b
    let L := 1+t/K
    let ε := X/(K*σ₀)
    let l := L+j*E/K
    let η := max (ε-j*d*D/K) 0
    collapseBound f τ σ₀ ≤ L*a*b + ε*b^2 ∧
    collapseBound f τ σ₀+j*r*(penalty f τ-D*b) ≤ l*a*b + η*b^2 := by
  intro q t d u K D E X a b r L ε l η
  obtain ⟨ha,_,hA,hX⟩ := o.common_area_bounds
  obtain ⟨_,_,hJ₁,hJ₂⟩ := o.penalty_regions
  obtain ⟨_,hb,_,_,_,hJ⟩ := o.penalty_bounds
  have hd : 0 ≤ d := sub_nonneg.mpr o.lt.le
  have hD : 0 ≤ D := sub_nonneg.mpr o.orient
  have hu : 0 < u := by unfold u q t; linarith only [o.cuts.2.2.2.2.1]
  have hk : 0 < K := add_pos_of_pos_of_nonneg hu hd
  have hx : area f-commonArea f ≤ X :=
    le_min (by unfold E; linarith only [ha,hb]) hX
  have hL := Sharp.basic_loss hk hσ₀ (lowerCut (flipOuter f)).2.1 hb hJ₁
    (hJ₂.trans (mul_le_mul_of_nonneg_right hx hb))
  have hr : r ≤ E := by unfold r E a b; linarith only [hA]
  have hA' : area f ≤ a+(K-d)*D := by
    unfold K a D u q t
    linarith only [hX]
  exact ⟨hL,Sharp.shifted_loss hk hd hD ha hb hj hr
    (hJ.trans (mul_le_mul_of_nonneg_right hA' hb)) hL⟩

#print axioms Onset.trial_loss
end Colouring.Continuum
