module

public import StrictLiftMarkBox

@[expose] public section


/-! W11–W18. Weighted triple mass across both interfaces. -/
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

def surplus (a z U β:ℝ) := z*a^2 + ((a+z)*a*z-z*U) + (a+z-β)*z^2
def collisions (a z U β:ℝ) :=
  z^2*a^2-(a+z)*z*U + (z^2*(a+z)*(a-β)-z^2*U)+(a+z-β)*z^3

variable (hv:Bounded v) (d:Regime g h l)
include a b c hv d
theorem mean_move :
    triple v (breadth g l) (missing h) = triple v (J g l) (missing h)+
      surplus (mass v (J g l)) (mass v (Strip.band g))
        (box v (J g l) (J g l) (incomingTrace g l)) (mass v (leftSet g l)) := by
  let z:=mass v (Strip.band g)
  let w:=mass v (J g l)+z
  let U:=before v (breadth g l) (missing h)
  let T:=before v (J g l) (missing h)
  let A:=before v (J g l) (markA g l)
  have he:Bounded (missing h):=paid_bd c.blocks.meas
  have ht : Bounded T:=before_bd hv measurableSet_Ioo he
  have ha : Bounded A:=before_bd hv measurableSet_Ioo (markA_bd a.flat.meas l)
  have h₁ : box v (J g l) (J g l) U=box v (J g l) (J g l) (fun p=>T p+z) :=
    box_congr v measurableSet_Ioo measurableSet_Ioo ((inner a b c hv d).mono fun _ h x y=>(h x y).1)
  have h₂ : box v (J g l) (Strip.band g) U=box v (J g l) (Strip.band g) (fun p=>w-A p) :=
    box_congr v measurableSet_Ioo measurableSet_Ioo ((border a b c hv d).mono fun _ h x y=>(h x y).1)
  have h₃ : box v (Strip.band g) (J g l) U=box v (Strip.band g) (J g l) (fun _=>0) :=
    box_congr v measurableSet_Ioo measurableSet_Ioo (external a b c v)
  have h₄ : box v (Strip.band g) (Strip.band g) U=
      box v (Strip.band g) (Strip.band g) (fun _=>w-mass v (leftSet g l)) :=
    box_congr v measurableSet_Ioo measurableSet_Ioo ((band_pair a b c hv d).mono fun _ h x y=>(h x y).1)
  rw [triple,triple,←box_before hv he,←box_before hv he,
    box_parts hv (before_bd hv measurableSet_Ioo he) measurableSet_Ioo measurableSet_Ioo
      (pieces g l) (breadth_split a c),h₁,h₂,h₃,h₄,box_add hv ht (Bounded.const z),
      box_sub hv (Bounded.const w) ha,box_const,box_const,box_const,box_const]
  unfold A T w z
  rw [mark_box hv a.flat.meas,surplus]
  ring

#print axioms mean_move

end Colouring.Continuum.Residual.Arms.Lift
