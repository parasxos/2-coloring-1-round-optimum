module

public import StrictLiftMean

@[expose] public section


/-! W11–W18. Weighted overlapping windows across both interfaces. -/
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

variable (hv:Bounded v) (d:Regime g h l)
include a b c hv d
set_option maxHeartbeats 600000 in
theorem joint_move :
    joint v (breadth g l) (missing h) = joint v (J g l) (missing h)+
      2*mass v (Strip.band g)*triple v (J g l) (missing h)+
      collisions (mass v (J g l)) (mass v (Strip.band g))
        (box v (J g l) (J g l) (incomingTrace g l)) (mass v (leftSet g l)) := by
  let z:=mass v (Strip.band g)
  let w:=mass v (J g l)+z
  let U:=fun p=>before v (breadth g l) (missing h) p*after v (breadth g l) (missing h) p
  let T:=before v (J g l) (missing h)
  let D:=after v (J g l) (missing h)
  let A:=before v (J g l) (markA g l)
  have he:Bounded (missing h):=paid_bd c.blocks.meas
  have ht : Bounded T:=before_bd hv measurableSet_Ioo he
  have hd : Bounded D:=after_bd hv measurableSet_Ioo he
  have ha : Bounded A:=before_bd hv measurableSet_Ioo (markA_bd a.flat.meas l)
  have hb : Bounded (Swap.bandBit g l) := Bounded.one.indicator (H_meas ..)
  have h₁ : box v (J g l) (J g l) U=box v (J g l) (J g l)
      (fun p=>T p*D p+z*T p+z*D p+z^2-w*z*incomingTrace g l p) :=
    box_congr v measurableSet_Ioo measurableSet_Ioo ((inner a b c hv d).mono fun _ h x y=>(h x y).2)
  have h₂ : box v (J g l) (Strip.band g) U=box v (J g l) (Strip.band g)
      (fun p=>w*z-w*z*Swap.bandBit g l p.1-z*A p) :=
    box_congr v measurableSet_Ioo measurableSet_Ioo ((border a b c hv d).mono fun _ h x y=>(h x y).2)
  have h₃ : box v (Strip.band g) (J g l) U=box v (Strip.band g) (J g l) (fun _=>0) := by
    refine box_congr v measurableSet_Ioo measurableSet_Ioo ?_
    filter_upwards [external a b c v] with p hp x y
    unfold U
    rw [hp x y,zero_mul]
  have h₄ : box v (Strip.band g) (Strip.band g) U=
      box v (Strip.band g) (Strip.band g) (fun _=>(w-mass v (leftSet g l))*z) :=
    box_congr v measurableSet_Ioo measurableSet_Ioo ((band_pair a b c hv d).mono fun _ h x y=>
      congrArg₂ (·*·) (h x y).1 (h x y).2)
  have hN:= (Bounded.const z).mul ht
  have hD:= (Bounded.const z).mul hd
  have hQ:= (Bounded.const (w*z)).mul (incoming_bd a.flat.meas l)
  have hY:= (Bounded.const (w*z)).mul (hb.comp (measurable_fst (β:=I)))
  rw [joint,
    box_parts hv ((before_bd hv measurableSet_Ioo he).mul (after_bd hv measurableSet_Ioo he))
      measurableSet_Ioo measurableSet_Ioo (pieces g l) (breadth_split a c),h₁,h₂,h₃,h₄,
    box_sub hv ((((ht.mul hd).add hN).add hD).add (Bounded.const _)) hQ,
    box_add hv (((ht.mul hd).add hN).add hD) (Bounded.const _),
    box_add hv ((ht.mul hd).add hN) hD,box_add hv (ht.mul hd) hN,
    box_sub hv ((Bounded.const _).sub hY) ((Bounded.const _).mul ha),
    box_sub hv (Bounded.const _) hY]
  simp only [box_scale,box_const]
  unfold A T D w z
  rw [mark_box hv a.flat.meas,band_box,box_before hv he,box_after hv he _ _ measurableSet_Ioo,
    triple,collisions,joint]
  ring

#print axioms joint_move

end Colouring.Continuum.Residual.Arms.Lift
