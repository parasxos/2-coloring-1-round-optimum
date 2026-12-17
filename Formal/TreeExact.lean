module

public import TreeExactReduction
public import TreeMatchOptimal
public import StrictMatchNext
public import SharpMatchCore
public import SharpMatchClosure

@[expose] public section


/-! Exact unrestricted one-round two-colouring. The residual weighted
comparison excludes the last possible counterexample. -/

open Set MeasureTheory Filter Distributed2Coloring
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large
variable {f g h : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

include a b c
theorem frame_excluded : False := by
  obtain ⟨r,hp,hr,_⟩:=transport a b c
  obtain ⟨hu,hu'⟩:=small_gap a b c hp hr
  have hs:=source a b c hp hr
  have he:=area_core a b c hp hr hu
  have ho:=Lifting.stable a b c hr
  have hstep : Step.Advance (residual g l) r := by
    intro k v p' ck hl hb
    obtain ⟨w,t⟩:=Step.next_layer hs ck ho hu' he hl hb
    exact ⟨w,_,t.wider,Step.Layer.bare hs ck ho t (Step.Layer.optimal hs ck ho t)⟩
  obtain ⟨v,h₀,h₁,ht,hb,hn⟩:=necessary a b c hp hr hstep
  exact closure a b c hp hr hu v h₀ h₁ ht hb hn

#print axioms frame_excluded
end Colouring.Continuum.Residual.Arms.Swap

namespace Colouring
open Continuum

/-- The tree construction attains the infimum over all admissible
continuum rules, with the root specified by Parameters. -/
theorem optimum : Exact := by
  by_contra he
  obtain ⟨_,_,_,_,_,_,_,_,_,_,a,b,c⟩:=residual_counterexample he
  exact Residual.Arms.Swap.frame_excluded a b c

/-- The unrestricted optimum in the original algorithm model, together
with attainment and the lower bound in the continuum model. -/
theorem unrestricted_optimum {x k : ℝ} (p : Parameters x k) :
    ClassicalAlgorithm.pStar = ENNReal.ofReal (P k) ∧ IsLeast uniformScores (P k) :=
  ⟨(exact_consequences optimum p).2, optimum x k p⟩

/-- Parameter-free form of the exact result. -/
theorem pStar_exact : ClassicalAlgorithm.pStar = ENNReal.ofReal (P Tree.u) :=
  (unrestricted_optimum parameters).1

#print axioms optimum
#print axioms unrestricted_optimum
#print axioms pStar_exact
end Colouring
