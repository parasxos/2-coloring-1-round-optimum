module

public import TreeMatchJoin
public import TreeFlatIteration
public import StrictResidualFinal
public import FlatReduction

@[expose] public section


/-! The residual denominator is positive and the normalized rule
satisfies all analytic inequalities of the final small-gap test. -/

open Set MeasureTheory Filter Distributed2Coloring
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring
open Continuum Continuum.Residual Continuum.Residual.Arms

theorem residual_counterexample (he:¬ Exact) :
    ∃ (f g h:Continuum.Rule) (e X s m l:I) (p:Strip.Blocks) (n:ℕ),
    Endpoint f g e X s m ∧ FlatLow f (lowerCut (flipOuter f)) ∧ Frame f g h l p n := by
  obtain ⟨f,g,e,X,s,m,a,b⟩:=flat_counterexample he
  obtain ⟨h,l,p,n,c⟩:=Residual.residual a b (OneFlat.area_zero a b)
  exact ⟨f,g,h,e,X,s,m,l,p,n,a,b,c⟩

#print axioms residual_counterexample
end Colouring
