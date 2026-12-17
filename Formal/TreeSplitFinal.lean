module

public import TreeSplitMerged
public import TreeStripInduction
public import StrictResetFinal

@[expose] public section


/-! A09. Every new layer has exactly the terminal width. Given the
residual shell conclusion at each continuation depth, finitely many
resets and the exact triangular comparison exclude a positive area. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Endpoint
open ZPlateau Hessian Strip

variable {f g : Rule} {e X s m : I} (a : Endpoint f g e X s m)
include a

theorem spacing : Strip.Spacing f g := by
  intro h l p β b _ c _
  obtain ⟨r,hr,hv⟩ := b.blocks.last
  have he : σ l < r := by
    change 1-(l:ℝ) < (r:ℝ)
    linarith only [hr,show 0 < bCut f from a.active.bpos]
  have hw := (Split.joint b a c he hv).lengths a (unitInterval.symm_le_symm.mpr c.low.le)
  change 1-(l:ℝ)-(1-(β:ℝ)) = (r:ℝ)-(1-(l:ℝ)) at hw
  linarith only [hr,hw]

theorem spike_of_tail (hB : 0 < area (flipOuter f))
    (ht : ∀ {h l p}, Prefix f g h l p → (l:ℝ) < spikeTarget f → Tail g (rm f) l) : False := by
  refine Strip.impossible a hB ?_ a.spacing
  intro h l p b hl
  exact layer_or_triangle a b hB hl (ht b hl)

#print axioms spacing
#print axioms spike_of_tail
end Colouring.Continuum.Endpoint
