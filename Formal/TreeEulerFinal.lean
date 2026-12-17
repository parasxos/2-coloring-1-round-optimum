module

public import TreeEulerCount
public import TreeEulerPrice
public import StrictIntervalMass

@[expose] public section


/-! R10. The Euler identity on the original optimal representative.
Only a single band marker is needed. The derivative fixes the full parent
price even when some residual decisions are indifferent. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Mark
open ZPlateau Hessian Strip Large
variable {f g h : Rule} {e X s m l : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

set_option maxHeartbeats 650000 in
private lemma normalize {q t u l e : ℝ} (hu : 0 < u) (hv : u=1-q-t) :
    let d := q-t
    u^3 * Euler.exactPrice (1/u) (d/u) ((t-l)/u) (e/u) =
      1+u*t*q-(t*q*q+t*(1-t)*q+q*(1-q)+(1-q))-
      l*((q-2*d)*(1-q-e) - (1-2*d-e)*(l-e)/2 + (l-e)*(2*l-e)/6)-2*l*d*(1-l) := by
  dsimp only [Euler.exactPrice,Cubic.Q]
  field_simp
  rw [hv]
  ring

include a b c
theorem value :
    3*Tree.M (event h)-4*Tree.J (event h) = 1+u g*t g*q g := by
  have he := le_antisymm (a.term.sel.best _ (event_meas c.blocks.meas))
    (Split.best c.blocks.meas c.blocks.opt _ (event_meas a.flat.meas))
  have hg := agreement_event a.flat.meas
  rw [a.term.sel.score] at hg
  change completedIidOptimum (volume : Measure I) =
    1-2*Tree.M (event g)+2*Tree.J (event g) at hg
  have hk := OneFlat.paired_kappa a b
  rw [c.pure,Sharp.κ₀] at hk
  have hm := total_mass a b c
  unfold Large.gap at hm
  linarith only [hm,he,hg,hk,same_mean a b c.blocks]

theorem euler_exact :
    interface g h l = Large.gap g*(u g)^3*
      Euler.exactPrice (1/u g) (Large.gap g/u g) (height g l/u g) (bCut f/u g) := by
  have he := marked_count a b c
  rw [value a b c,extPay,stripPay] at he
  have hh : height g l = t g-l := by
    change 1-(l:ℝ)-(1-t g) = t g-l
    ring
  rw [hh,mul_assoc,Large.gap,normalize (upos a.term.sel) rfl]
  dsimp only [Large.gap] at he
  linarith only [he]

#print axioms euler_exact
end Colouring.Continuum.Residual.Mark
