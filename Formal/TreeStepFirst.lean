module

public import TreeStepBelow

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip
open Hessian (W N D W_true W_false)
open WeightedLayer (Guard Stable plateauRank plateauLength TerminalData)
open Collapse (Bounded bbits)
open Colouring.Tree (weight)
variable {f:Rule} {r x y : I}

open Mark (nextW)
open Lift (mass_upper)
variable {S T₁ T₂:Set I} {k:ℝ}


/-! W17. The score difference from removing low ranks up to the
terminal cut. No optimality assumption enters this identity. -/
namespace Pins
variable (d:Pins f r)
include d
theorem first_charge :
    let k:=1-(r:ℝ)
    let p:=1-t f
    let j:=q f-r
    let F:=t f-r
    let v:=1-q f
    let A:=WeightedLayer.total f
    priceAt f (Ioi r) k =
      priceAt f (Ioi (endT f)) k+F*(k^2*p+F*j*v-F*A) := by
  intro k p j F v A
  have hf:=d.state.meas
  have ha:=d.state.alt
  have hi:=payment_bd ha r
  have hx:MeasurableSet (Ioo r (lowerCut f)):=measurableSet_Ioo
  have ht:MeasurableSet (Ioo r (endT f)):=measurableSet_Ioo
  have hv:MeasurableSet (Ioi (lowerCut f)):=measurableSet_Ioi
  have hs:MeasurableSet (Ioo (endT f) (lowerCut f)):=measurableSet_Ioo
  have il:= (line_bd hx ht hi).comp measurable_swap
  have it:=tile_bd ht hv (k^2)
  have ih:=wedge_bd hs (upperTrace_mono ha).measurable (F*k)
  have hh:=integral_congr_ae d.low_difference
  rw [integral_sub (window_bd hf measurableSet_Ioi k).int (window_bd hf measurableSet_Ioi k).int,
    integral_add (il.add it).int ih.int,integral_add il.int it.int,window_int _ measurableSet_Ioi,
    window_int _ measurableSet_Ioi,line_swap hx ht hi,tile_int ht hv,wedge_int hs
      (upperTrace_mono ha).measurable,d.payment_int,d.tail_eq,massIoo d.state.right.le,
    mass_upper] at hh
  unfold k p j F v A
  change _ - _ = _ * (t f-r) + (t f-r)*(1-q f)*_ + _ at hh
  linarith only [hh]

theorem first_complement :
    let k:=1-(r:ℝ)
    let p:=1-t f
    let j:=q f-r
    let F:=t f-r
    let v:=1-q f
    let A:=WeightedLayer.total f
    priceAt f (Ioi r) k =
      priceAt (rev f) (Ioi (endT f)) (p-F)+F*(k^2*p+F*j*v-F*A+p^3) := by
  have he:=flip_price d.state.meas (show MeasurableSet (Ioi (endT f)) from measurableSet_Ioi) (1-(r:ℝ))
  rw [mass_upper,show (endT f:ℝ)=t f from rfl,show 2*(1-t f)-(1-(r:ℝ))=1-t f-(t f-r) by ring] at he
  dsimp only
  rw [he,d.first_charge]
  ring

end Pins
#print axioms Pins.first_complement

end Colouring.Continuum.Residual.Arms.Step

