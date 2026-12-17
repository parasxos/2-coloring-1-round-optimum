module

public import StrictCrossCount

@[expose] public section


/-! R07. Matching the unrestricted optimum excludes all overshoots, including equality. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.CrossStrip
open ZPlateau Hessian Strip Large OneFlat ResetData
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (c : Prefix f g h l p)

lemma matched {k:Rule} (ha : Selected g) (hk : Measurable k) : score g k (edge g) ≤
    (3+Sharp.κ₀)/8 * (1-2*t g)^4 := by
  let S := piece g k (edge g)
  have hs : MeasurableSet S := piece_meas hk _ _
  have ht : small g < edge g := ha.orient.trans_lt (left_core ha)
  let e := Tree.expand ht
  let E := Prod.map e (Prod.map e e) ⁻¹' S
  have he := Tree.expand_meas ht
  have hE : MeasurableSet E := hs.preimage (he.prodMap (he.prodMap he))
  have heq : (Tree.affine ht).triple.pull E = S := by
    ext x
    have eq (h : x ∈ Ioc (small g) (edge g) ×ˢ Ioc (small g) (edge g) ×ˢ Ioc (small g) (edge g)) :
        (Tree.affine ht).triple.e x ∈ E ↔ x ∈ S := by
      change (Tree.expand ht (Tree.norm (small g) (edge g) x.1),
        Tree.expand ht (Tree.norm (small g) (edge g) x.2.1),
        Tree.expand ht (Tree.norm (small g) (edge g) x.2.2)) ∈ S ↔ _
      rw [Tree.expand_norm ht h.1,Tree.expand_norm ht h.2.1,Tree.expand_norm ht h.2.2]
    refine ⟨fun h => (eq h.2).mp h.1,fun h => ?_⟩
    have h' : x ∈ Ioc (small g) (edge g) ×ˢ Ioc (small g) (edge g) ×ˢ Ioc (small g) (edge g) :=
      ⟨Ioo_subset_Ioc_self h.2.1,Ioo_subset_Ioc_self h.2.2.1,Ioo_subset_Ioc_self h.2.2.2⟩
    exact ⟨(eq h').mpr h,h'⟩
  have hw : (Tree.affine ht).w = 1-2*t g := by
    change 1-t g-t g = _
    ring
  have hi := ha.best _ hE
  have hv := agreement_event ha.meas
  rw [ha.score] at hv
  change completedIidOptimum (volume : Measure I) =
    1-2*Tree.M (event g)+2*Tree.J (event g) at hv
  have hh : Tree.M E-Tree.J E ≤ (3+Sharp.κ₀)/8 := by
    unfold Sharp.κ₀
    linarith only [hi,hv]
  change (1-2*t g)*Tree.M S - Tree.J S ≤ _
  rw [← heq,Tree.Scale.M_pull _ hE,Tree.Scale.J_pull _ hE,hw]
  linarith only [mul_le_mul_of_nonneg_right hh (show 0≤(1-2*t g)^4 by positivity)]


include a b c
theorem layer (hd : q g - t g ≤ 0.08) (ha : area f=0) (hl : (l:ℝ)<t g) (ht : Tail g 0 l) :
    ∃ β : I, Layer f g h l β := by
  obtain ⟨β,d⟩ := wide a b c hl ht ha
  have hk := (reset a c ha d).1
  have hu := before_of a b c hd ha hl.le (gap a d).le hk (same_score a b c ha d)
    (on_gate a b c ha d) (ring_count a b c ha d hl) (matched a.term.sel hk)
  exact ⟨β,d.wider,(unitInterval.symm_lt_symm.mp hu).trans_eq (end_cut a b).symm,d.cube,d.approach⟩

#print axioms layer


end Colouring.Continuum.CrossStrip
