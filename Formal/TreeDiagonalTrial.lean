module

public import TreeLowFormula
public import SharpHigh
public import SharpRate

@[expose] public section


/-! F04. Equal insertions at the two endpoints. The shift in price
cancels the entire mean of the low trial, so no optimality statement
about the changed law enters the argument. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open Colouring.Tree

namespace Collapse
variable {f : Rule} {s : I} {τ α β : ℝ}

theorem two_insertions (a : Onset τ f) (hs : (s:ℝ) = 1-τ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    let T := τ+2*β
    let l := 1+α
    let r := 1-(q f:ℝ)
    let u := U f + r*α
    let v := V f + (1-(t f:ℝ))*α
    τ*m f s-j f s+(τ+M₀ f τ)*α+base f τ*α^2 +
      β*(2*T*l^2+(l-T)*(u+v)) + β^2*(2*u+v-(l-T)*(r+l))-r*β^3 ≤
      T*(l+β)^3/3 + 8*gamma*T^4 := by
  have hw := bLowWeight f s α
  have hl : 0 < ∫ i, lowWeight f s α i := by rw [lowWeight_mass a hs]; positivity
  have hT : 0 < τ+2*β := by linarith only [a.pos,hβ]
  have h := high_support a.meas hw (lowWeight_nn _ _ hα) hl (exL_meas a.alt _) (exR_meas f s)
    (ex_disjoint a hs) (fun _ hp => exL_high hp) (exL_full a hs) (exR_full a hs) hβ hT
  dsimp only at h
  rw [lowWeight_mass a hs,lowWeight_tail a hs α a.orient,exL_area a hs,exR_area a hs] at h
  rw [← low_gain a hs]
  dsimp only [lowMean,lowJoint,U,V]
  linarith only [h]

end Collapse

open Collapse in
theorem Onset.diagonal_trial {f : Rule} {s : I} {τ σ₀ x : ℝ}
    (a : Onset τ f) (hs : (s:ℝ) = 1-τ) (hσ : 0 < σ₀) (hgap : Gap f τ σ₀) (hx : 0 ≤ x) :
    DiagonalTrial f τ σ₀ x := by
  have hi := two_insertions a hs hx hx
  have hl := improved_loss a hs hσ hgap
  have hm := congrArg (· * x) (a.contact.moments a.pos).1
  dsimp only [DiagonalTrial,directionCost,Collapse.M₀,Collapse.base,Collapse.U,Collapse.V,
    Collapse.q,Collapse.t] at hi ⊢
  linarith only [hi,hl,hm,a.contact.1]

end Colouring.Continuum
#print axioms Colouring.Continuum.Onset.diagonal_trial
