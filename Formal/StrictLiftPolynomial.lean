module

public import StrictLiftJoint
public import StrictLiftBase

@[expose] public section


/-! W11–W18. Homogeneous cancellation of the scaled optimal value under the strip identity. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Lift
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)

open Hessian (W W_false W_true)
variable {v:I→ℝ} {S T₁ T₂:Set I} {V:Pair→ℝ} {F:T→ℝ}

set_option maxHeartbeats 1000000 in
lemma parent_algebra {N u z a e β U Q κ L t R m j:ℝ}
    (ht:t=(N*u-u-z)/2) (hr:R=(N*u+u+z)/2) (hl:L=(N*u-u-z)/2-(a-u))
    (hq:Q=(8-N*(N-3)^2-3*N*(N-1)^2+12*κ*N^4)/96) :
    floorScore t z R+((u+z)*(m+surplus a z U β)-(j+2*z*m+collisions a z U β)+
      (primitive u z R-primitive u z (a+z))+L*stripMove u z e) -
      (N*u)^4*((3+κ)/8)=
    (u-z)*m-j+base N u z a e β U Q := by
  rw [ht,hr,hl,hq]
  unfold floorScore surplus collisions primitive stripMove base
  ring

include a b c
theorem coefficient :
    let N:=1/u g
    Cubic.Q N (Large.gap g/u g) (bCut f/u g)=
      (8-N*(N-3)^2-3*N*(N-1)^2+12*Sharp.κ₀*N^4)/96 := by
  have he:=(cubic_inputs a b c).kappa
  dsimp only [Cubic.Q]
  linarith only [congrArg (fun x=>x*(1/u g)) he]

omit b in
theorem optimal_score : Hessian.value h=(3+Sharp.κ₀)/8 := by
  have eq := le_antisymm (a.flat.opt.1 h c.blocks.meas.nullMeasurable) (c.blocks.opt g a.flat.meas)
  simp only [point,tilt,zero_mul,add_zero] at eq
  rw [a.term.sel.score,agreement_event c.blocks.meas] at eq
  change completedIidOptimum (volume : Measure I) = 1-2*Tree.M (event h)+2*Tree.J (event h) at eq
  unfold Hessian.value Sharp.κ₀
  linarith only [eq]

#print axioms parent_algebra
#print axioms coefficient
#print axioms optimal_score

end Colouring.Continuum.Residual.Arms.Lift
