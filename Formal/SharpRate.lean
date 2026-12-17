module

public import SharpTrialLoss

@[expose] public section


/-! The rate bound of alt-delta §3. The only trial value needed
for a chosen j is x = j*r in equation (4) of alt-contact.
The inequality at that value is an explicit hypothesis. -/

noncomputable section
namespace Colouring.Sharp

def gainRate (t j l η C₂ C₃ C₄ E : ℝ) :=
  t - lossFactor l η / j - j*(C₂+max C₃ 0*(j*E)+C₄*(j*E)^2)

private theorem poly_cost {j E r C₂ C₃ C₄ H : ℝ}
    (hj : 0 < j) (hr : 0 ≤ r) (he : r ≤ E) (hc : H ≤ C₂) (hu : 0 ≤ C₄) :
    H*(j*r)^2 + C₃*(j*r)^3 + C₄*(j*r)^4 ≤
      (C₂ + max C₃ 0*(j*E) + C₄*(j*E)^2)*(j*r)^2 := by
  have h₀ := mul_nonneg hj.le hr
  have h₁ := mul_le_mul_of_nonneg_left he hj.le
  have h₂ := mul_le_mul (le_max_left C₃ 0) h₁ h₀ (le_max_right _ _)
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₁ 2) hu
  linarith only [mul_le_mul_of_nonneg_right (add_le_add (add_le_add hc h₂) h₃) (sq_nonneg (j*r))]

theorem trial_rate {t j l η C₂ C₃ C₄ E a b L₀ D J T H : ℝ}
    (hj : 0 < j) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b ≤ E)
    (hc : H ≤ C₂) (hu : 0 ≤ C₄)
    (hη : η < l)
    (hL : L₀+j*(a+b)*(J-D*b) ≤ l*a*b + η*b^2)
    (ht : let x := j*(a+b);
      -L₀ + (t*a+(t+D)*b-J-T)*x - H*x^2 - C₃*x^3 - C₄*x^4 ≤ 0) :
    gainRate t j l η C₂ C₃ C₄ E*(a+b)^2 ≤ (a+b)*T := by
  have hw := hL.trans (quadratic_loss hη a b)
  have hp := poly_cost (C₃ := C₃) hj (add_nonneg ha hb) he hc hu
  have hz : j*(lossFactor l η / j) = lossFactor l η := mul_div_cancel₀ _ hj.ne'
  apply le_of_mul_le_mul_left _ hj
  dsimp only [gainRate] at ht ⊢
  linarith only [ht,hp,hw,congrArg (· * (a+b)^2) hz]

theorem ratio_of_rate {r T g : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ T) (hg : 0 < g)
    (he : g*r^2 ≤ r*T) : r ≤ 1/g*T := by
  rcases hr.eq_or_lt with h|h
  · rw [← h]
    positivity
  · rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hg]
    apply le_of_mul_le_mul_left _ h
    linarith only [he]

end Colouring.Sharp

open MeasureTheory Set
open scoped unitInterval
namespace Colouring.Continuum

open Colouring.Tree

def directionCost (f : Rule) (τ : ℝ) :=
  let q := (lowerCut f:ℝ)
  let t := (lowerCut (flipOuter f):ℝ)
  2*M (event f)-τ-(1-τ)*(q*(1-q)+t*(1-t)-area f-area (flipOuter f))

/-- The diagonal specialization of the unshifted finite trial. -/
def DiagonalTrial (f : Rule) (τ σ₀ x : ℝ) : Prop :=
  let q := (lowerCut f:ℝ)
  let t := (lowerCut (flipOuter f):ℝ)
  let d := 1-τ
  let K := 1-q-t+d
  let X₁ := area f-commonArea f
  let L₀ := collapseBound f τ σ₀
  let T := directionCost f τ;
  -L₀+(t*commonArea f+q*area (flipOuter f)-penalty f τ-T)*x
    -(192*gamma*τ^2+2*d-1-q*K+X₁)*x^2
    +(1-q+τ/3-256*gamma*τ)*x^3-(1/3+128*gamma)*x^4 ≤ 0

variable {f : Rule} {τ σ₀ j : ℝ}

theorem Onset.rate_of_trial (o : Onset τ f) (hσ : 0 < σ₀) (hj : 0 < j)
    (hγ : 0 ≤ gamma)
    (hT : 0 ≤ directionCost f τ)
    (ht : DiagonalTrial f τ σ₀ (j*(commonArea f+area (flipOuter f)))) :
    let q := (lowerCut f:ℝ)
    let t := (lowerCut (flipOuter f):ℝ)
    let d := 1-τ
    let u := 1-q-t
    let K := u+d
    let D := q-t
    let E := area f+area (flipOuter f)
    let X := min E (u*D)
    let r := commonArea f + area (flipOuter f)
    let L := 1+t/K
    let ε := X/(K*σ₀)
    let l := L+j*E/K
    let η := max (ε-j*d*D/K) 0
    let C₂ := 192*gamma*τ^2+2*d-1-q*K+X
    let C₃ := 256*gamma*τ-(1-q)-τ/3
    let C₄ := 1/3+128*gamma
    let g := Sharp.gainRate t j l η C₂ C₃ C₄ E
    η < l → 0 < g → r ≤ 1/g * directionCost f τ := by
  intro q t d u K D E X r L ε l η C₂ C₃ C₄ g hη hg
  obtain ⟨ha,_,hA,hX⟩ := o.common_area_bounds
  have hb := o.penalty_bounds.2.1
  have he : commonArea f+area (flipOuter f) ≤ E := by unfold E; linarith only [hA]
  have hx : area f-commonArea f ≤ X :=
    le_min (by unfold E; linarith only [ha,hb]) hX
  have hC : 192*gamma*τ^2+2*d-1-q*K+(area f-commonArea f) ≤ C₂ :=
    add_le_add_right hx _
  have h₄ : 0 ≤ C₄ := by unfold C₄; positivity
  have hL := (o.trial_loss hσ hj.le).2
  apply Sharp.ratio_of_rate (add_nonneg ha hb) hT hg
  apply Sharp.trial_rate hj ha hb he hC h₄ hη hL
  dsimp only [DiagonalTrial,C₃,C₄,K,u,q,t,d] at ht ⊢
  linarith only [ht]

#print axioms Onset.rate_of_trial
end Colouring.Continuum
