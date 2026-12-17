module

public import StrictLargeCount

@[expose] public section


/-! A12. The measure of the admissible pairs and the exact single and joint increments. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Hessian Strip Colouring.Tree Removal
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))


variable {d : I} (c : Prefix f g h l p) (k : Slab p l d r)
lemma mono_piece (g h : Rule) (hd : d≤r) : piece g h d ⊆ piece g h r :=
  fun _ hv => ⟨hv.1,⟨hv.2.1.1,hv.2.1.2.trans_le hd⟩,
    ⟨hv.2.2.1.1,hv.2.2.1.2.trans_le hd⟩,hv.2.2.2.1,hv.2.2.2.2.trans_le hd⟩

lemma pair_meas (ha : Alternating g) (r : I) : MeasurableSet (pairSet g r) :=
  ((measurableSet_Ioo.preimage measurable_fst).inter
    (measurableSet_lt ((upperTrace_mono ha).measurable.comp measurable_fst)
      measurable_snd)).inter (measurableSet_Iio.preimage measurable_snd)

include a b
lemma band_width : (∫ x in Strip.band g, width g x) = area f := by
  let h := OneFlat.flat a b
  have he : (∫ x in Iio (lowerCut (flipOuter g)), width g x) = 0 := by
    apply integral_eq_zero_of_ae
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Iio]
    filter_upwards [h.flat,width_trace h.meas h.alt h.opt] with x hx hw hs
    rw [hw (lt_of_lt_of_le hs h.leL),hx hs,q,sub_self];rfl
  rw [← a.area_left,area,initial_split (width_int h.meas h.alt) h.leL,he,zero_add]

lemma pair_mass (hr : edge g≤r) :
    volume.real (pairSet g r) = (q g-t g)*((r:ℝ)-q g)-area f := by
  let h := OneFlat.flat a b
  have hm := pair_meas h.alt r
  have he : volume.real (pairSet g r) =
      (∫ x in Strip.band g, ((r:ℝ)-q g)-width g x) := by
    erw [← integral_indicator_one hm,Measure.volume_eq_prod,
      integral_prod _ ((integrable_const 1).indicator hm),← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards [width_trace h.meas h.alt h.opt] with x hx
    by_cases h₁ : x∈Strip.band g
    · have h₂ : (fun y => (pairSet g r).indicator (1:Pair→ℝ) (x,y)) =
          (Ioo (upperTrace g x) r).indicator (1:I→ℝ) := by
        funext y
        simp [indicator,pairSet,gate,h₁.1,h₁.2]
      erw [h₂,integral_indicator_one measurableSet_Ioo,massIoo ((show upperTrace g x≤edge g from
        h.cap x h₁.2).trans hr),indicator_of_mem h₁,hx h₁.2]
      ring
    rw [indicator_of_notMem h₁]
    apply integral_eq_zero_of_ae
    filter_upwards with y
    exact indicator_of_notMem (show (x,y)∉pairSet g r from fun hy => h₁ hy.1.1) _
  rw [he,integral_sub (integrable_const _) (width_int h.meas h.alt).integrableOn,
    setIntegral_const,smul_eq_mul,band_mass a.term.sel,band_width a b]

theorem single_mass_cross (hh : Measurable h) (ht : lowerCut (flipOuter g)≤d) (hr : d≤r) (hw : edge g≤r)
    (hs : piece g h r \ piece g h d =ᵐ[volume] midSet g d r ∪ endSet g d r) :
    M (piece g h r)-M (piece g h d) =
      ((r:ℝ)-d)*(((r:ℝ)-t g)*((d:ℝ)-t g)+((q g-t g)*((r:ℝ)-q g)-area f)) := by
  have he : MeasurePreserving (fun v:T => ((v.1,v.2.1),v.2.2)) volume volume :=
    volume_preserving_prodAssoc.symm
  have hm : MeasurableSet (pairSet g r ×ˢ Ioo d r) := (pair_meas a.flat.alt r).prod measurableSet_Ioo
  have hu : volume.real (endSet g d r) = volume.real (pairSet g r ×ˢ Ioo d r) :=
    he.measureReal_preimage hm.nullMeasurableSet
  have hj : Disjoint (midSet g d r) (endSet g d r) :=
    disjoint_left.mpr fun _ hl hr => hr.2.1.not_gt hl.2.2.2
  rw [Tree.M,Tree.M,← measureReal_sdiff (mono_piece g h hr) (piece_meas hh g d),
    measureReal_congr hs,measureReal_union hj
      (show MeasurableSet (endSet g d r) from hm.preimage he.measurable),
    hu,midSet,tailSet,tailSet,vprod,vprod,vprod,pair_mass a b hw,
    massIoo (ht.trans hr),massIoo ht,massIoo hr]
  unfold t
  unfold q
  ring

theorem single_mass_of (hh : Measurable h) (hd : edge g≤d) (hr : d<r)
    (hs : piece g h r \ piece g h d =ᵐ[volume] midSet g d r ∪ endSet g d r) :
    M (piece g h r)-M (piece g h d) =
      ((r:ℝ)-d)*(((r:ℝ)-t g)*((d:ℝ)-t g)+((q g-t g)*((r:ℝ)-q g)-area f)) :=
  single_mass_cross a b hh (a.term.sel.orient.trans ((left_core a.term.sel).le.trans hd))
    hr.le (hd.trans hr.le) hs

include c k in
theorem single_mass :
    M (piece g h r)-M (piece g h d) =
      ((r:ℝ)-d)*(((r:ℝ)-t g)*((d:ℝ)-t g)+((q g-t g)*((r:ℝ)-q g)-area f)) :=
  single_mass_of a b c.meas (slab_edge a b c k) k.span (single_diff a b c k)

theorem joint_mass_cross (hh : Measurable h) (ht : lowerCut (flipOuter g)≤d) (hr : d≤r) (hw : edge g≤r)
    (hjoint : both (piece g h r) \ both (piece g h d) =ᵐ[volume] productSet g d r) :
    J (piece g h r)-J (piece g h d) =
      ((r:ℝ)-d)*((q g-t g)*((r:ℝ)-q g)-area f)*((d:ℝ)-t g) := by
  have he : MeasurePreserving (fun v:Tree.Quad => ((v.1,v.2.1),v.2.2)) volume volume :=
    volume_preserving_prodAssoc.symm
  have hm : MeasurableSet (pairSet g r ×ˢ Ioo d r ×ˢ tailSet g d) :=
    (pair_meas a.flat.alt r).prod (measurableSet_Ioo.prod measurableSet_Ioo)
  have hu : volume.real (productSet g d r) = volume.real (pairSet g r ×ˢ Ioo d r ×ˢ tailSet g d) := by
    rw [← he.measureReal_preimage hm.nullMeasurableSet]
    congr 1
    ext v
    exact and_assoc
  have hj : both (piece g h d) ⊆ both (piece g h r) :=
    fun _ hv => ⟨mono_piece g h hr hv.1,mono_piece g h hr hv.2⟩
  rw [Tree.J,Tree.J,← measureReal_sdiff hj (both_meas (piece_meas hh g d)),
    measureReal_congr hjoint,hu,tailSet,vprod,vprod,
    pair_mass a b hw,massIoo ht,massIoo hr]
  unfold t
  unfold q
  ring

theorem joint_mass_of (hh : Measurable h) (hd : edge g≤d) (hr : d<r)
    (hjoint : both (piece g h r) \ both (piece g h d) =ᵐ[volume] productSet g d r) :
    J (piece g h r)-J (piece g h d) =
      ((r:ℝ)-d)*((q g-t g)*((r:ℝ)-q g)-area f)*((d:ℝ)-t g) :=
  joint_mass_cross a b hh (a.term.sel.orient.trans ((left_core a.term.sel).le.trans hd))
    hr.le (hd.trans hr.le) hjoint

include c k in
theorem joint_mass :
    J (piece g h r)-J (piece g h d) =
      ((r:ℝ)-d)*((q g-t g)*((r:ℝ)-q g)-area f)*((d:ℝ)-t g) :=
  joint_mass_of a b c.meas (slab_edge a b c k) k.span (joint_diff a b c k)

#print axioms single_mass
#print axioms joint_mass

end Colouring.Continuum.Large
