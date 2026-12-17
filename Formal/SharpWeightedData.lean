module

public import SharpSupportPrelude

@[expose] public section


/-! W08. Scalar consequences of the Euler identity, the two payments,
the parent exchange and deletion at the price of the retained interval.
All lengths in this section are divided by the central length. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize

def revenue (N z h e κ i j:ℝ) :=
  let L := (N-1-z)/2-h
  let c := h+z
  let k := 1-z
  let S := e*(z-e)
  (1+3*κ)/24*k^4+L*e*(z/2-e/3)+z*(1/6-h^2/2-h^3/3)+c*S+
    c^2*((i-z)*j+z*(j+c)+2*k*c/3)-
    z^2*(h*(1+h)+(N+1)/8)-z^3*(h+5/12)-3*z^4/8

structure Given (N z h e κ H i j A B : ℝ) : Prop where
  midpoint : H = h+z/2
  inputs : ∃ n, Cubic.Inputs N z e κ h n
  small : z<0.077
  tall : 0.078<h
  cap : h≤0.125
  left : 0.18< i+h ∧ i+h<0.48
  right : 0.34<j+h+z ∧ j+h+z<0.6
  ga : 0≤A
  gb : 0≤B
  xa : A<0.05
  xb : B<0.04
  shellA : i*A ≤ i*j*(1-2*H-i-j)-h*(h+z)-e*(z-e)
  shellB : j*B ≤ i*j*(1-2*H-i-j)-h*(h+z)-e*(z-e)
  shell : (1-i-j)*(i*A+j*B)-A*B ≤ (1-i-j)*(i*j*(1-2*H-i-j)-h*(h+z)-e*(z-e))
  exchange : 0≤(h+z)*((j+z-i)*(1-h-z-i-j)+B-A)-
    z*(A-1/4-2*(h+z)^2+(j+h+z-1/2-2*(h+z))^2)-((N-1-z)/2-h)*(z-e)
  price : (h+z)*((j+h+z)*(1+h-(j+h+z)+2*z)-A) = Euler.exactPrice N z h e
  deletion : Cubic.Q N z e ≤ revenue N z h e κ i j

variable {N z h e κ H i j A B : ℝ}
namespace Given
variable (a:Given N z h e κ H i j A B)
include a
lemma zp : 0<z := a.inputs.choose_spec.zp
lemma hp : 0<h := a.inputs.choose_spec.hp
lemma cp : 0<h+z := add_pos a.hp a.zp
lemma ip : 0< i := by linarith only [a.left.1,a.cap]
lemma jp : 0<j := by linarith only [a.right.1,a.cap,a.small]
lemma pos : 0<H := by linarith only [a.midpoint,a.hp,a.zp]
lemma sum : i+j<1-2*H := by
  have he := a.inputs.choose_spec
  apply lt_of_mul_lt_mul_left _ (mul_pos a.ip a.jp).le
  linarith only [a.shellA,mul_nonneg a.ip.le a.ga,mul_pos a.hp a.cp,
    mul_pos he.ep (show 0<z-e by linarith only [he.cap,a.zp])]

lemma short : e ≤ 0.8*z :=
  a.inputs.choose_spec.short_spacing a.cap (by linarith only [a.small])

lemma capH : H<0.1266 := by
  have v := a.inputs.choose_spec
  have he := v.charge a.short (show (0.16:ℝ) ≤ 0.8*(1-0.8) by norm_num)
  have hc := v.cube
  have h₀ : H^2=h*(h+z)+z^2/4 := by rw [a.midpoint];ring
  rw [show 1-2*h-z=1-2*H by rw [a.midpoint];ring] at hc
  by_contra! h
  have hw := pow_le_pow_left₀ (show 0≤1-2*H by linarith only [a.sum,a.ip,a.jp])
    (show 1-2*H≤1-2*0.1266 by linarith only [h]) 3
  linarith only [hw,he,hc,h₀,pow_le_pow_left₀ (by norm_num) h 2,pow_le_pow_left₀ a.zp.le a.small.le 2]

lemma capC : h+z<0.1651 := by linarith only [a.capH,a.small,a.midpoint]

lemma spacing :
    |((N-1-z)/2-h)*(e-3*z/4)| ≤ 9*z^2/32 := by
  have v := a.inputs.choose_spec
  refine abs_le.mpr ⟨?_,v.move_cap⟩
  rw [← v.depth]
  linarith only [mul_le_mul_of_nonneg_right v.lower v.ep.le,sq_nonneg (4*e-3*z)]

#print axioms spacing
#print axioms capH
end Given
end Colouring.Continuum.Residual.Localize
