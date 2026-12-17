module

public import StrictMatchFresh
public import StrictMatchReach
public import StrictLargeSlab

@[expose] public section


/-! K09. The complementary cube increment at weighted price, using
the same disjoint products as in the one-flat shell count. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large Colouring.Tree
variable {g h: Rule} {r l i d w x y: I} {p: Blocks}
variable (a:Source g r)
include a

lemma pair_mass (hr : cEdge g r≤w) :
    volume.real (pairSet g w) = (q g-t g)*((w:ℝ)-q g)-WeightedLayer.total g := by
  let h := a.pins.state
  have hm := pair_meas h.alt w
  have he : volume.real (pairSet g w) =
      (∫ x in Strip.band g, ((w:ℝ)-q g)-WeightedLayer.rise g x) := by
    erw [← integral_indicator_one hm,Measure.volume_eq_prod,
      integral_prod _ ((integrable_const 1).indicator hm),← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h₁ : x∈Strip.band g
    · have h₂ : (fun y => (pairSet g w).indicator (1:Pair→ℝ) (x,y)) =
          (Ioo (upperTrace g x) w).indicator (1:I→ℝ) := by
        funext y
        simp [indicator,pairSet,gate,h₁.1,h₁.2]
      erw [h₂,integral_indicator_one measurableSet_Ioo,massIoo ((show upperTrace g x≤cEdge g r from
        (a.bound h₁.2).le).trans hr),indicator_of_mem h₁,WeightedLayer.rise]
      ring
    rw [indicator_of_notMem h₁]
    apply integral_eq_zero_of_ae
    filter_upwards with y
    exact indicator_of_notMem (show (x,y)∉pairSet g w from fun hy => h₁ hy.1.1) _
  rw [he,integral_sub (integrable_const _) (WeightedLayer.rise_int h.alt).integrableOn,
    setIntegral_const,smul_eq_mul,a.mass,show (∫ x in Strip.band g, WeightedLayer.rise g x) = WeightedLayer.total g from a.pins.rise_eq le_rfl]

theorem single_mass_cross (hh : Measurable h) (ht : endT g≤d) (hr : d≤w) (hw : cEdge g r≤w)
    (hs : piece g h w \ piece g h d =ᵐ[volume] midSet g d w ∪ endSet g d w) :
    M (piece g h w)-M (piece g h d) =
      ((w:ℝ)-d)*(((w:ℝ)-t g)*((d:ℝ)-t g)+((q g-t g)*((w:ℝ)-q g)-WeightedLayer.total g)) := by
  have he : MeasurePreserving (fun v:T => ((v.1,v.2.1),v.2.2)) volume volume :=
    volume_preserving_prodAssoc.symm
  have hm : MeasurableSet (pairSet g w ×ˢ Ioo d w) := (pair_meas a.pins.state.alt w).prod measurableSet_Ioo
  have hu : volume.real (endSet g d w) = volume.real (pairSet g w ×ˢ Ioo d w) :=
    he.measureReal_preimage hm.nullMeasurableSet
  have hj : Disjoint (midSet g d w) (endSet g d w) :=
    disjoint_left.mpr fun _ hl hr => hr.2.1.not_gt hl.2.2.2
  rw [Tree.M,Tree.M,← measureReal_sdiff (mono_piece g h hr) (piece_meas hh g d),
    measureReal_congr hs,measureReal_union hj
      (show MeasurableSet (endSet g d w) from hm.preimage he.measurable),
    hu,midSet,tailSet,tailSet,vprod,vprod,vprod,pair_mass a hw,
    massIoo (ht.trans hr),massIoo ht,massIoo hr]
  unfold t endT
  unfold q
  ring

theorem joint_mass_cross (hh : Measurable h) (ht : endT g≤d) (hr : d≤w) (hw : cEdge g r≤w)
    (hjoint : both (piece g h w) \ both (piece g h d) =ᵐ[volume] productSet g d w) :
    J (piece g h w)-J (piece g h d) =
      ((w:ℝ)-d)*((q g-t g)*((w:ℝ)-q g)-WeightedLayer.total g)*((d:ℝ)-t g) := by
  have he : MeasurePreserving (fun v:Tree.Quad => ((v.1,v.2.1),v.2.2)) volume volume :=
    volume_preserving_prodAssoc.symm
  have hm : MeasurableSet (pairSet g w ×ˢ Ioo d w ×ˢ tailSet g d) :=
    (pair_meas a.pins.state.alt w).prod (measurableSet_Ioo.prod measurableSet_Ioo)
  have hu : volume.real (productSet g d w) = volume.real (pairSet g w ×ˢ Ioo d w ×ˢ tailSet g d) := by
    rw [← he.measureReal_preimage hm.nullMeasurableSet]
    congr 1
    ext v
    exact and_assoc
  have hj : both (piece g h d) ⊆ both (piece g h w) :=
    fun _ hv => ⟨mono_piece g h hr hv.1,mono_piece g h hr hv.2⟩
  rw [Tree.J,Tree.J,← measureReal_sdiff hj (both_meas (piece_meas hh g d)),
    measureReal_congr hjoint,hu,tailSet,vprod,vprod,
    pair_mass a hw,massIoo ht,massIoo hr]
  unfold t endT
  unfold q
  ring

omit a in
def accrued (g h:Rule) (r w:I) := priceAt (rev h) (Ioo (endT g) w) (1+(r:ℝ)-2*t g)

omit a in
lemma accrued_eq (hh:Measurable h) (g:Rule) (r w:I) :
    accrued g h r w = (1+(r:ℝ)-2*t g)*Tree.M (piece g h w)-Tree.J (piece g h w) := by
  have he:event (rev h)=(event h)ᶜ := by ext v; simp [event,rev]
  rw [accrued,price_eq (rev_meas hh) measurableSet_Ioo,he]; rfl

set_option maxHeartbeats 600000 in
theorem slab_score_cross (hh:Measurable h) (ht:endT g≤d) (hw:d≤w) (he:cEdge g r≤w)
    (hentry : ∀ᵐ v : T, lowerCut (flipOuter g)<v.1 → gate g v.2.1 v.2.2 → h v = true)
    (hs : piece g h w \ piece g h d =ᵐ[volume] midSet g d w ∪ endSet g d w) :
    accrued g h r w - accrued g h r d = prim g r w - prim g r d +
      ((w:ℝ)-d)^2*((coreK g r*coreD g-WeightedLayer.total g)/2-coreK g r*((w:ℝ)-d)/3) := by
  have hm := single_mass_cross a hh ht hw he hs
  have hj := joint_mass_cross a hh ht hw he (joint_diff_of a.pins.order.le hentry hs)
  rw [accrued_eq hh,accrued_eq hh,show ∀ x y z u v:ℝ, x*y-z-(x*u-v)=x*(y-u)-(z-v) by intros;ring,hm,hj]
  simp only [prim,coreK,coreD,t,q]
  ring

#print axioms slab_score_cross
end Colouring.Continuum.Residual.Arms.Step
