module

public import StrictLiftRect

@[expose] public section


/-! W11–W18. Signed increments of the retained mass and the retained collision on a full strip. -/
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

variable {d:I} (k:Slab p l d r) (hv:Bounded v)

include a b c k hv
theorem single_slab :
    solo v (piece g h r)-solo v (piece g h d)=
      mass v (tailSet g r)*(mass v (Ioo d r)*mass v (tailSet g d))+
      mass v (Strip.band g)*(mass v (Ioo (lowerCut g) r)*mass v (Ioo d r)) := by
  let E:=Strip.band g ×ˢ Ioo (lowerCut g) r ×ˢ Ioo d r
  have he : piece g h r \ piece g h d=ᵐ[volume] midSet g d r∪E := by
    refine (single_diff a b c.blocks k).trans ?_
    filter_upwards [last_rect a c d r] with u hu
    exact or_congr Iff.rfl hu
  have hs : Disjoint (midSet g d r) E := disjoint_left.mpr fun _ h h'=>h'.2.2.1.not_gt h.2.2.2
  have hm : MeasurableSet E := measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  have hi := (pow3 hv).int
  rw [solo,solo,←setIntegral_sdiff (piece_meas c.blocks.meas g d) hi.integrableOn
    (mono_piece g h k.span.le),setIntegral_congr_set he,
    setIntegral_union hs hm hi.integrableOn hi.integrableOn,midSet,power3_rect,power3_rect]

theorem joint_slab :
    duo v (piece g h r)-duo v (piece g h d)=
      mass v (Strip.band g)*(mass v (Ioo (lowerCut g) r)*(mass v (Ioo d r)*mass v (tailSet g d))) := by
  have he := (joint_diff a b c.blocks k).trans (product_rect a c d r)
  have hs : Tree.both (piece g h d)⊆Tree.both (piece g h r) :=
    fun _ h=>⟨mono_piece g _ k.span.le h.1,mono_piece g _ k.span.le h.2⟩
  rw [duo,duo,←setIntegral_sdiff (Tree.both_meas (piece_meas c.blocks.meas g d))
    (pow4 hv).int.integrableOn hs,setIntegral_congr_set he,power4_rect]

#print axioms single_slab
#print axioms joint_slab


end Colouring.Continuum.Residual.Arms.Lift
