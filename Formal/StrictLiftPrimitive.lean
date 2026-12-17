module

public import StrictLiftSlab

@[expose] public section


/-! W11–W18. Single-strip score increments telescope in weighted ranks. -/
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

def primitive (U z a:ℝ) := U*a^3/3+z*(U+2*z)*a^2/2-z^2*(U+z)*a
def stripMove (U z e:ℝ) := U*e*(z/2-e/3)

variable {d:I} (k:Slab p l d r) (hv:Bounded v)
include a b c k hv
theorem move_cost (U:ℝ) :
    let z:=mass v (Strip.band g)
    let e:=mass v (Ioo d r)
    gain v (piece g h r) (U+z)-gain v (piece g h d) (U+z) =
      primitive U z (mass v (tailSet g r))-primitive U z (mass v (tailSet g d))+
      e*stripMove U z e := by
  intro z e
  have hs : small g≤d := a.term.sel.orient.trans ((child_gap a c.blocks).1.le.trans k.low)
  have he : mass v (tailSet g r)=mass v (tailSet g d)+e :=
    split_interval hv.int hs k.span.le
  have hq : lowerCut g≤r := (child_gap a c.blocks).1.le.trans (k.low.trans k.span.le)
  have hq' : mass v (Ioo (lowerCut g) r)=mass v (tailSet g d)+e-z :=
    eq_sub_of_add_eq' ((split_interval hv.int a.term.sel.orient hq).symm.trans he)
  have h₁ := single_slab a b c k hv
  have h₂ := joint_slab a b c k hv
  rw [gain,gain,sub_sub_sub_comm,←mul_sub,h₁,h₂,hq',he]
  unfold primitive stripMove e z
  ring

#print axioms move_cost


end Colouring.Continuum.Residual.Arms.Lift
