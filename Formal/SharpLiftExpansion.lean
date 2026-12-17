module

public import SharpLiftHits

@[expose] public section


/-! W12, W15 and W18. The strip widths change in proportion to
the new strip length. The remaining terms are polynomial in the
increments of the parent and of its interface. -/
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Lift

def stripPart (u z e L v w d:ℝ) :=
  v*d*(e*(z-e))-u*d^2*(e*(2*e-z)/(2*L))+(v*L/2+u*d)*w*e

def rest (N u z a β U Q:ℝ) :=
  let h:=a-u
  let c:=h+z
  (-u)*a^3/3+z*u*a^2/2 + z*c*U+z^2*(c*β-h*a-(N+1)*u^2/8) -
    z^3*(h+5*u/12)-3*z^4/8-Q*u^4

def restPart (N u z a β U Q v w d j x y:ℝ) :=
  let h:=a-u
  let c:=h+z
  let b:=d-v
  let m:=b+w
  (-u)*a*d^2-v*a^2*d+z*u*d^2/2+(z*v+w*u)*a*d+w*v*a^2/2+
    z*c*y+(z*m+w*c)*x+w*m*U+
    z^2*(m*j-b*d-(N+1)*v^2/8)+2*z*w*(c*j+m*β-h*d-b*a-(N+1)*u*v/4)+
    w^2*(c*β-h*a-(N+1)*u^2/8)-
    3*z*w^2*(h+5*u/12)-3*z^2*w*(b+5*v/12)-9*z^2*w^2/4-6*Q*u^2*v^2

set_option maxHeartbeats 800000 in
lemma strip_quad (u z e L v w d:ℝ) (hL:0<L) :
    quad (fun x=>(u+v*x)*(L+d*x)*(e*(L+d*x)/L)*((z+w*x)/2-e*(L+d*x)/L/3)) =
      stripPart u z e L v w d := by
  unfold quad stripPart
  field_simp
  ring

set_option maxHeartbeats 1800000 in
lemma rest_quad (N u z a β U Q v w d j x y:ℝ) :
    quad (fun t=>rest N (u+v*t) (z+w*t) (a+d*t) (β+j*t) (U+x*t+y*t^2) Q) =
      restPart N u z a β U Q v w d j x y := by
  unfold rest restPart
  dsimp only
  simp only [quad_add,quad_sub]
  unfold quad
  ring

lemma cost_eq (N u z a e β U Q τ μ r R:ℝ) (hL:0<slot N u z a) :
    cost N u z a e β U Q τ μ r R =
      stripPart u z e (slot N u z a) (2+μ) μ (-τ+(N-1)+N*μ/2) +
      restPart N u z a β U Q (2+μ) μ (τ+2) (τ+1) (τ*(a-β)+a-r*R) (τ+1) := by
  rw [←strip_quad _ _ _ _ _ _ _ hL,←rest_quad,←quad_add]
  unfold cost
  dsimp only
  congr 1
  funext x
  have he : (N*(u+(2+μ)*x)-(u+(2+μ)*x)-(z+μ*x))/2-(a+(τ+2)*x-(u+(2+μ)*x)) =
      slot N u z a+(-τ+(N-1)+N*μ/2)*x := by unfold slot;ring
  have hu : U+(τ*(a-β)+a)*x+(τ+1)*x^2-r*x*R=U+(τ*(a-β)+a-r*R)*x+(τ+1)*x^2 := by ring
  unfold base rest
  dsimp only
  rw [he,hu]
  unfold slot
  rw [neg_mul,neg_div]
  abel

#print axioms cost_eq
end Colouring.Continuum.Residual.Arms.Lift
