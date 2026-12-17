module

public import SharpEqual

@[expose] public section


/-! E07 and P02. The common quadratic exclusion starts from these
real inequalities. Both the null and reverse comparisons use the same
two branches for the clipped crossing. -/

noncomputable section
namespace Colouring.Sharp

def cutCurvature (k k₀ : ℝ) :=
  1/4-(k+2*k₀)/4+0.068*(k^2+2*k*k₀+3*k₀^2)

def cutCore (t q w A B A₀ T : ℝ) :=
  let u := 1-q-t
  let z := w-t
  let e := q-w
  w*t*e*z+A*B+w*((q+t)*e+A₀+w*z)*T/u+(w^2/2+(1-2*w)^2/128)*z^2

structure CutBudget (v t q w W T A B A₀ Aw Q : ℝ) : Prop where
  low : 0.29 < t
  unequal : t < q
  high : q < v
  top : v ≤ 0.37269
  base : 1-2*v ≤ 0.2554
  left : t ≤ w
  right : w ≤ q
  Wpos : 0 ≤ W
  Tpos : 0 ≤ T
  Bpos : 0 ≤ B
  Awpos : 0 ≤ Aw
  clipped : A₀ ≤ A
  area : A ≤ W+(1-q-t)*(q-t)
  total : W+T < 0.0067
  bound : 0.87*t*(W+T) ≤ t^2*(1-q-t)-Sharp.base v
  lower : 2*(v-w)^2*cutCurvature (1-2*w) (1-2*v) ≤ Q
  zeroB : w = t → B ≤ T*(1+A₀/(1-q-t)^2)
  zero : w = t → Q ≤ (2*W+t*(q-t))*B+t*A₀*T/(1-q-t)^2
  interior : t < w →
    let u := 1-q-t
    0.87*t*W+(t-(q-t)-t*(q-w)/u)*T ≤ t^2*u-Sharp.base v
  midB : t < w → B ≤ T*(1+(q-w)/(1-q-t))
  midA : t < w → Aw ≤ W+(1-q-t)*(w-t)+(w+(w-t))*(q-w)
  ordinary : t < w →
    let z := w-t
    let M := max (1-w-t) t
    Q ≤ cutCore t q w A B A₀ T + z*Aw*(M-t+B/M) + z^4
  strong : t < w → 0.365 ≤ t →
    let z := w-t
    let u := 1-q-t
    Q ≤ cutCore t q w A B A₀ T + z*Aw*B/(1-w-t) -
      0.095*(u-T/t)*z^2 + (1.25*z^2+11*z*Aw)^2/3

end Colouring.Sharp
