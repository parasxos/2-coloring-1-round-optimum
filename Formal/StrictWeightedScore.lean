module

public import StrictWeightedCount

@[expose] public section


/-! W07. The exact unweighted score in the residual, without assuming independent optimality there. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)

include a b c
theorem breadth_collision : Tree.J (piece g g (σ l))=collision h (breadth g l) := by
  have he : piece g h (σ l) =ᵐ[volume] piece g g (σ l) := by
    filter_upwards [c.blocks.residual] with v hv
    by_cases hm : v∈hcube (tailSet g (σ l))
    · have hh : h v = g v := hv hm.1.2 hm.2.1.2 hm.2.2.2
      simp only [piece,event,mem_inter_iff,mem_compl_iff,mem_setOf_eq,hh]
    exact iff_of_false (fun he => hm he.2) (fun he => hm he.2)
  exact (stats_congr he).2.symm.trans (event_count c.blocks.meas measurableSet_Ioo).2

variable (d:Regime g h l)
include d
theorem score_formula : unweighted g h l =
    iscore (q g) (t g) (u g) (bCut f) (l:ℝ) Sharp.κ₀ -
    (1-2*t g)*(2*Strip.L g l^2*Large.gap g + 2*Strip.L g l*Large.gap g^2 + Large.gap g^3) +
    Large.gap g^2*((Strip.L g l+Large.gap g)^2+Strip.L g l^2) -
    cRank g l*Large.gap g*(U g l+Large.gap g*β g l) := by
  rw [←interval_score a b c,score,interval_mass a b c,adjusted_mass a b c d,
    breadth_collision a b c,collision_count a b c d,unweighted,cRank,height_id]
  unfold price u Large.gap
  ring

#print axioms score_formula


end Colouring.Continuum.Residual.Arms
