module

public import TreeLossRefund

@[expose] public section


/-! W15 (4) specialized to θ=1 and λ=2/5. This is a polynomial
calculation; the placement counts themselves remain analytic inputs. -/
noncomputable section
namespace Colouring.Weighted

def combinedCost (q t β h z N Q L e S Z b A B A₀ G : ℝ) :=
  let a := 1+h
  let c := h+z
  let f := t-c
  let j := q-c
  let K := a+c-q-t
  let U₀ := β*(a-β)-A₀
  let I := f*j+h+z*(3/2-a+β)-z^2+Z
  let H := 24*Q-1+h*c-(q-b)*K+A+(N-1)*z^2/2+(N-1)^2*Z-2*(N-1)*S
  let M := (q+t)*K-2*h*(c+1)-z-A-B-2*S+2*(N-1)*Z
  let M₁ := N*Z+U₀-S-e-h*β+β*z
  let M₂ := L*e-N*(N-1)*Z+N*(2*S+e-z^2/2-z)-24*Q-S-e+h*z+h+z^2+2*z+1
  let M₃ := L*e/2-N^2*Z/4+N*(S/2+e/2-z^2/8-z/2-1/8)-6*Q-h^2/2+h*β-h*z+
    β*z-5*z^2/8+z/4+3/8
  I+(H-G)-M-0.4*(M₁+M₂+0.4*M₃)

def refCost (q t h z N Q L e S Z : ℝ) :=
  combinedCost q t q h z N Q L e S Z (q-t) 0 0 0 0

def baseF (K D H : ℝ) :=
  0.2912+K-1.35*K^2+H*(2.42*K-3.78-0.82*D)-2.92*H^2+0.15*D^2+D*(0.2*K-0.5)

theorem displacement_cost (q t h z N Q L e S Z b A B G : ℝ) :
    combinedCost q t q h z N Q L e S Z b A B A G =
      refCost q t h z N Q L e S Z + 2.4*A+B+(1+h+(h+z)-q-t)*(b-(q-t))-G := by
  unfold refCost combinedCost
  ring

set_option maxHeartbeats 1000000 in
theorem baseline {q t h z N Q L e S Z H K D : ℝ}
    (hH : H=h+z/2) (hk : K=1+2*H-q-t) (hd : D=q-t) (hl : L=(N-1)/2-H) :
    (1-K+h)*((t-(h+z))+z+0.4*(h+z)) - refCost q t h z N Q L e S Z =
      baseF K D H + 0.02*(3.94-N)+1.44*(1.5*H-(24*Q-1))+
      z*(0.55+0.06*N+0.94*H-0.69*K-0.01*D)+(0.41-0.18*N)*z^2+
      (0.72*N-0.48*H-1.04)*(e-0.75*z)+(2.88*N-4.8)*(S-0.1875*z^2)-(1.2*N-2)^2*Z := by
  subst K D L H
  unfold baseF refCost combinedCost
  ring

def reverseZ (N H t z L e S Z : ℝ) :=
  (0.18*t-0.08*H+0.64-0.48*N)*z + (0.48*(L+N)-0.8)*e+(2.88*N-4.8)*S-
  (1.2*N-2)^2*Z+(1.31-0.72*N)*z^2

set_option maxHeartbeats 1000000 in
theorem reverse_base {q t h z N Q L e S Z H K f j D b A B G X : ℝ}
    (hH : H=h+z/2) (hk : K=1+2*H-q-t) (hd : D=q-t)
    (hf : f=t-(h+z)) (hj : j=q-(h+z))
    (hx : X=j+t-(b-D)+(z+0.4*(h+z))-2*A/K) :
    X*(f-B/f) - combinedCost q t t h z N Q L e S Z b A B B G =
      t*(1-q)+0.4*t*(1-t)+1.56*H*t+(q+t)*K-2.6*H-3.48*H^2-
      0.02*(N-1)-1.44*(24*Q-1)+reverseZ N H t z L e S Z-
      (2+2*f/K)*A-1.4*B-X*B/f-(f+K)*(b-D)+G := by
  subst X K D f j H
  unfold combinedCost reverseZ
  ring

#print axioms displacement_cost
#print axioms baseline
#print axioms reverse_base
end Colouring.Weighted
