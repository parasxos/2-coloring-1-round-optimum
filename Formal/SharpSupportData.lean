module

public import SharpEulerData

@[expose] public section


/-! W02 and W04. Quantities in units of the central length. The
first group of strict tests precedes the reflection. The second
requires the improved Euler inequality after reflection. -/
noncomputable section
namespace Colouring.Continuum.Residual.Support

def m (z h j:ℝ) := 1-2*h-z-j
def b (z h j:ℝ) := j+h+z
def C (z h:ℝ) := Euler.C z h 0.16
def P (z h j:ℝ) := C z h/j
def B (z h j:ℝ) := max (m z h j^2/4-P z h j) 0
def A (z h i j:ℝ) := Euler.W z h 0.16 i j/i
def G (z h i j:ℝ) := A z h i j/j
def δ (z h j:ℝ) :=
  4*Cubic.Q₀-1/6+h^3/12-h/4+z*(h^2/4-h/8+245/1000-5/16)+
    z^2*(3*h/16+245/1000-23/64)+29*z^3/192+(h+z)*(j-(1-h)/2)^2
def R (z h j:ℝ) :=
  let c := h+z
  let v := 1-z-j
  let β := b z h j
  let R₀ := max (max (c*v-h*β) (c*(v+max c (2*z)-β))) 0/β
  let F := max (j^2+c*(2*z-h)) 0/β
  max R₀ (F*z/(2*h+z))
def nextR (z h j:ℝ) := max (z*(1-z-j)/(j+z)-h) 0
def den (z h x:ℝ) := h*z+(h+z)*x
def slope (z h:ℝ) :=
  h^2*z*(2*h+z)/(den z h (0.18-h)*den z h (0.48-h))
def intercept (z h:ℝ) := h^2*(0.18-h-z)/den z h (0.18-h)-slope z h*(0.18-h)

structure Valid (z h i j:ℝ) : Prop where
  zp : 0<z
  zcap : z≤0.096
  hp : 0.068≤h
  hcap : h≤0.125
  ilower : z≤ i
  jpos : 0<j
  right : 2*z≤b z h j
  total : i+j<1-2*h-z
  nonneg : 0≤Euler.W z h 0.16 i j
  cube : 27*C z h ≤ (1-2*h-z)^3
  test : δ z h j ≤ R z h j*A z h i j

structure First (z h i j:ℝ) : Prop where
  high : 2*(h+z)<b z h j
  second : z*A z h i j<j*(h*j-z^2)
  sep : max (B z h j+z^2-P z h j) 0*A z h i j < 4*h*j*(P z h j-z^2)
  disc : z*j*(1-b z h j)^2 < 4*(h+z)*C z h

structure Last (z h i j:ℝ) : Prop where
  small : z<0.077
  large : 0.078<h
  bmin : 0.34<b z h j
  bmax : b z h j<0.60
  Bmax : B z h j<0.04
  Amax : A z h i j<0.05
  left : 2*(0.18-h)< m z h j
  right : m z h j<2*(0.48-h)
  start : (0.18-h)*(m z h j-(0.18-h))<P z h j
  stop : (0.48-h)*(m z h j-(0.48-h))<P z h j
  strict : z*(1-z)<(0.18-h)*(1-m z h j)+P z h j
  chord : max (m z h j-intercept z h) 0 ^ 2 < 4*(1+slope z h)*P z h j

def Conclusion (z h i j:ℝ) : Prop :=
  First z h i j ∧ (δ z h j ≤ nextR z h j*A z h i j → Last z h i j)

end Colouring.Continuum.Residual.Support
