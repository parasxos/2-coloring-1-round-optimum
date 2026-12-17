module

public import SharpMargin

@[expose] public section


/-! Scalar necessary conditions for an onset that fails the
conclusion of the two finite trials. All divisions have real
semantics. The checker verifies the signs of its denominators. -/

noncomputable section
namespace Colouring.Sharp

def trialGap (q t d B s : ℝ) :=
  d*(t-d)-q*B/d-(q-d)*s-(max (s-(q-t)) 0)^2/4

def baseLoss (q t d E s : ℝ) :=
  let u := 1-q-t
  let K := u+d
  lossFactor (1+t/K) (min E (u*(q-t))/(K*s))

def rateValue (q t d E γ s j : ℝ) :=
  let u := 1-q-t
  let K := u+d
  let τ := 1-d
  let X := min E (u*(q-t))
  let l := 1+t/K+j*E/K
  let η := max (X/(K*s)-j*d*(q-t)/K) 0
  gainRate t j l η (192*γ*τ^2+2*d-1-q*K+X) (256*γ*τ-(1-q)-τ/3)
    (1/3+128*γ) E

def stepValue (q t d A B R U : ℝ) :=
  let K := 1-q-t+d
  let c := q-d
  let h := t-d
  let P := t+B/h
  let Q := q+A/c
  let E := A+B
  let m₀ := minBound K c h P Q A B
  let C := max P Q/(h*K)
  let C' := (max P Q+m₀)/(h*K)
  absorption K d (q-t) C C' R (U/d) (min (min E ((h*E+(q-t)*B)/c)) (R*U))

structure BadContact (w D d A B T γ r : ℝ) : Prop where
  domain : 0.242 ≤ w ∧ w ≤ 0.426 ∧ 0 ≤ D ∧ D ≤ 0.276 ∧
    0.0875 ≤ d ∧ d ≤ 1/9 ∧ 0.242 ≤ w-D/2 ∧ w+D/2 ≤ 0.518
  nonneg : 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ T ∧ 0 ≤ r
  gamma : 0.006019297417 ≤ γ ∧ γ ≤ 310405/50937984 ∧
    γ ≤ (1+3*(0.2554*0.7446^2/4))/192 +
      d^2*((w+D/2-d)*(w-D/2-d)+2*(1-d)*d/3)/(8*(1-d)^4)
  bottom :
    let q := w+D/2
    let t := w-D/2
    let u := 1-2*w
    let K := u+d
    let c := q-d
    let h := t-d
    let M := (u-d)*c*h-d^2*(1-d)
    let E := A+B
    0 ≤ M ∧ M/c ≤ E ∧ E ≤ 2*M/h ∧ E ≤ (M+A*B/K)/h ∧ (M-D*B)/h ≤ E
  value : T = d-1/3+64*γ*(1-d)^3-d*(2*w*(1-w)-D^2/2-(A+B))
  direction : d*|(1-2*w)*D-A+B| ≤ T
  corners :
    let q := w+D/2
    let t := w-D/2
    let K := 1-2*w+d
    let c := q-d
    let h := t-d
    let P := t+B/h
    let Q := q+A/c
    T ≤ max (lowBound K c h P Q A B) (highBound K q t d P Q A B)
  rate :
    let q := w+D/2
    let t := w-D/2
    let K := 1-2*w+d
    let E := A+B
    let X := min E ((1-2*w)*D)
    ∀ s j : ℝ, 0 < s → 0 < j → 0 ≤ trialGap q t d B s →
      X/(K*s) < 1+t/K → 0 < rateValue q t d E γ s j →
      r ≤ 1/rateValue q t d E γ s j*T
  step :
    let q := w+D/2
    let t := w-D/2
    let K := 1-2*w+d
    let c := q-d
    let h := t-d
    let P := t+B/h
    let Q := q+A/c
    highBound K q t d P Q A B < 0 →
    minBound K c h P Q A B + Q*B/(h*K) ≤ h →
    ∀ R U : ℝ, 0 ≤ R → r ≤ R*T → T ≤ U → stepValue q t d A B R U < 1 →
      T ≤ absorbed K d (stepValue q t d A B R U)*D^2
  margin :
    let q := w+D/2
    let t := w-D/2
    let K := 1-2*w+d
    let X := min (A+B) ((1-2*w)*D)
    ∀ s R Z : ℝ, 0 < s → 0 ≤ trialGap q t d B s →
      X/(K*s) < 1+t/K → 0 ≤ R → r ≤ R*T → T ≤ Z*D^2 →
      resetMargin (1-d) d q t (q-d) (t-d) X γ R Z (baseLoss q t d (A+B) s) ≤ 0

end Colouring.Sharp
