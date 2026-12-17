module

public import StrictLiftBase
public import SharpChildAdjustment

@[expose] public section


/-! W12, W15 and W18. The two endpoint counts in the raw parent
coordinates. The nonnegative correction for displacement is separate. -/
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Lift

def hits (u z a q t b A B τ:ℝ) :=
  let c:=a-u+z
  let k:=u-z
  let f:=t-c
  let j:=q-c
  let v:=a-q
  let p:=a-t
  let U:=q*v-A
  let W:=t*p-B
  (τ+1)^2*(k^2-f*j)+(τ+1)*(4*k*a+U+W+c*(v+p))+
    (k*(v+b)-v*b-b^2-v^2-A+k*a-2*v*b+3*a^2-U-W-b*(p-b)+2*v*b)

def slot (N u z a:ℝ) := (N*u-u-z)/2-(a-u)

def topCost (N u z a e q t b A Q:ℝ) :=
  let h:=a-u
  let c:=h+z
  let K:=a+c-q-t
  let S:=e*(z-e)
  let Z:=e*(2*e-z)/(2*slot N u z a)
  (24*Q-1)*u^2+h*c-(q-b)*K+A+(N-1)*z^2/2+(N-1)^2*u*Z-2*(N-1)*S

def energy (N u z a e β q t b A₀ A B Q:ℝ) :=
  let h:=a-u
  let c:=h+z
  let K:=a+c-q-t
  let S:=e*(z-e)
  let L:=slot N u z a
  let Z:=e*(2*e-z)/(2*L)
  let Ci:=(t-c)*(q-c)+h*u+z*(3*u/2-a+β)-z^2+u*Z
  let Ch:=topCost N u z a e q t b A Q
  let M:=(q+t)*K-2*h*(c+u)-z*u-A-B-2*S+2*(N-1)*u*Z
  let M₁:=N*u*Z+β*(a-β)-A₀-S-e*u-h*β+β*z
  let M₂:=L*e-N*(N-1)*u*Z+N*(2*S+e*u-z^2/2-z*u)
    -24*Q*u^2-S-e*u+h*z+h*u+z^2+2*z*u+u^2
  let M₃:=L*e/2-N^2*u*Z/4+N*(S/2+e*u/2-z^2/8-z*u/2-u^2/8)
    -6*Q*u^2-h^2/2+h*β-h*z+β*z-5*z^2/8+z*u/4+3*u^2/8
  Ci+Ch-M-(2/5)*(M₁+M₂+(2/5)*M₃)

end Colouring.Continuum.Residual.Arms.Lift
