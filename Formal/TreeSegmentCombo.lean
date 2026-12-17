module

public import TreeSegmentPair
public import TreeSegmentDual

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Lift
open ZPlateau Strip Hessian
open WeightedLayer (Guard Stable plateauRank plateauLength TerminalData)
open Collapse (Bounded bbits)
open Colouring.Tree (weight)


variable {f:Rule} {r x y : I}

def base_mixed (f:Rule) (r:I) :=
  let v:=1-q f
  let p:=1-t f
  let U:=q f*v-WeightedLayer.total f
  let W:=t f*p-WeightedLayer.total (flipOuter f)
  4*(1-(r:ℝ))+U+W+(r:ℝ)*(v+p)

variable (d:Swap.Ready f r)
include d
lemma mixed_combo (hy:HighAt f y) (hy':HighAt (flipOuter f) y) :
    ∀ᵐ x:I,x<lowerCut f → x<lowerCut (flipOuter f) →
      bridge f r (x,y) = base_mixed f r-
        ((r:ℝ)-plateauLength (flipOuter f))*WeightedLayer.rise (flipOuter f) x-
        (r:ℝ)*WeightedLayer.rise f x-
        plateauLength (flipOuter f)*max ((upperTrace f x:ℝ)-plateauCut f) 0+
        (((∫ z,D f x z)-Hessian.outer f x y)-baseline f) := by
  let hf:=d.fit.meas
  let ha:=d.fit.alt
  have hh : ∀ᵐ p:I×I,threshold (flipOuter f) p=1 ↔ plateauRank (flipOuter f)<p.1 ∧
      plateauRank f<p.2 := by
    filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae d.fit.plateau] with p hp
    exact hp.trans and_comm
  have hu:=mixed_kernel hy' (flipOuter_meas hf) (flipOuter_alt ha) d.fit.response.flip
      d.fit.right d.closed' hh
  filter_upwards [mixed_kernel hy hf ha d.fit.response d.fit.left d.closed d.fit.plateau,hu,
    dual_missing d hy',d.fit.short] with x he ho hm hs hx ht
  have eq:=ho ht
  have hx':=hs (ht.trans_le d.fit.right)
  rw [max_eq_right (sub_nonpos.mpr (show (upperTrace (flipOuter f) x : ℝ) ≤ plateauCut (flipOuter f) from hx')),mul_zero,sub_zero] at eq
  change kernel (flipOuter f) r (x,y)=2-(∫ z,D f x z)-(∫ z,N f x z)-
    Hessian.outer (flipOuter f) x y-(r:ℝ)*(1+(upperTrace (flipOuter f) x:ℝ)) at eq
  rw [N_D hf,transpose hf] at eq
  have hh:=hm ht
  change ((∫ z,N f z x)-Hessian.outer (flipOuter f) x y)=_ at hh
  rw [baseline_eq (flipOuter_alt ha)] at hh
  rw [bridge,he hx,eq,m₁,baseline_eq ha]
  unfold base_mixed WeightedLayer.rise t plateauLength
  unfold WeightedLayer.rise plateauLength at hh
  linarith! only [hh]

#print axioms mixed_combo

end Colouring.Continuum.Residual.Arms.Lift
