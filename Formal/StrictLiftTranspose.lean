module

public import StrictLiftIncome

@[expose] public section


/-! W11–W18. Kernel transposition and the exact sum of the two lower endpoint placements. -/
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

open WeightedLayer (selected Pinned pairValue)
open Hessian (W W_false W_true)
variable (d:State f r)
theorem kernel_flip (f:Rule) (r:I) (p:Pair) :
    kernel (flipOuter f) r p.swap=kernel f r p := by
  have he:pairValue (flipOuter f) r p.swap=pairValue f r p:=by
    rw [pairValue,pairValue,add_comm ((inDeg _ _:I):ℝ),mul_comm ((inDeg _ _:I):ℝ),sub_right_comm]
    rfl
  have h₁:separated (flipOuter f) r p.swap=separated f r p:=by
    apply integral_congr_ae
    filter_upwards with z
    rw [sub_right_comm]
    rfl
  have h₂:Hessian.outer (flipOuter f) p.2 p.1=Hessian.outer f p.1 p.2:=by
    unfold Hessian.outer
    have hu:=integral_prod_swap (μ:=(volume:Measure I)) (ν:=volume)
      (fun z:Pair=>W f p.1 z.1 z.2*W f z.1 z.2 p.2)
    erw [←hu]
    apply integral_congr_ae
    filter_upwards with z
    rw [mul_comm]
    rfl
  erw [kernel,kernel,he,h₁,h₂]

def lowValue (f:Rule) (r:I) :=
  (1-(r:ℝ))^2-(t f-(r:ℝ))*(q f-(r:ℝ))

include d
theorem State.mixed :
    ∀ᵐ p:Pair,p.1<lowerCut (flipOuter f) → p.2<r →
      kernel f r p=lowValue f r-(q f-r)*WeightedLayer.rise (flipOuter f) p.1+gift f r p.1 := by
  filter_upwards [d.income,d.separated_zero,d.outer_zero] with p hi hs ho hx hy
  rw [kernel,hi hx hy,hs hx hy,ho hy,lowValue]
  ring

theorem State.ordered :
    ∀ᵐ p:Pair,p.1<lowerCut f → p.1<lowerCut (flipOuter f) → p.2<r →
      kernel f r p+kernel f r p.swap =
        2*lowValue f r-(q f-r)*WeightedLayer.rise (flipOuter f) p.1-
        (t f-r)*WeightedLayer.rise f p.1+gift f r p.1+gift (flipOuter f) r p.1 := by
  filter_upwards [d.mixed,d.flip.mixed] with p hi hs h₁ h₂ hy
  rw [←kernel_flip f r p.swap]
  simp only [Prod.swap_swap]
  rw [hi h₂ hy,hs h₁ hy]
  change _+(lowValue (flipOuter f) r-(t f-r)*WeightedLayer.rise f p.1+_)=_
  unfold lowValue t
  change _+((1-(r:ℝ))^2-(q f-(r:ℝ))*(q (flipOuter f)-(r:ℝ))-_+_)=_
  ring

#print axioms State.ordered

end Colouring.Continuum.Residual.Arms.Lift
