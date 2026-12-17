module

public import SharpMatchBinary

@[expose] public section


/-! K03. One exact homogeneous increment for adjoining strips of
the same length at the two ends of the retained interval. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Match

def lower (k f D A:ℝ) := f*(k^2*(k-f)+f*(f+D)*(k-f-D)-f*A+(k-f)^3)

set_option maxHeartbeats 800000 in
theorem increment (k f D A x d:ℝ) :
    let K:=k-2*f-D
    let L:=k-f+x
    let Le:=k-2*f
    let gain:=fun y => -y*(f*A+y*A/2+K*D^2/4)+y*d*((K*D-A)/2-K*d/3)
    (lower (k+2*x+2*d) (f+x+d) D A-base (k+2*x+2*d) K) -
      (lower (k+2*x) (f+x) D A-base (k+2*x) K) +
      d*L*(L+d)*Le + d*(D*(L+d-D)-A)*(Le-L)=gain (x+d)-gain x := by
  dsimp only [lower,base]
  ring

#print axioms increment
end Colouring.Continuum.Residual.Localize.Match
