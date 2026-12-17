module

public import StrictMatchPrice

@[expose] public section


/-! K05. Endpoint charges at the three positions on the intermediate band. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y z ξ : I} {p : Blocks}

variable (a:Source g r) (hl:cEdge g r < σ l)
open OneFlat (P₁)
private lemma pick {x y : I} {P : I → Prop} (h : x<y) (hp : ∀ᵐ i, P i) :
    ∃ i ∈ Ioo x y, P i := by
  have he : volume (Ioo x y) ≠ 0 := by
    rw [unitInterval.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne'
  exact Measure.exists_mem_of_measure_ne_zero_of_ae he (ae_restrict_of_ae hp)

include a hl
lemma prior_pin : ∀ᵐ ξ, ξ ∈ Strip.band g →
    (∫ z in J g l, incomingTrace g l (ξ,z)) = 0 := by
  have hh : ∀ᵐ w:I, ∀ᵐ p:Pair, cEdge g r < w → p.1 < lowerCut g →
      lowerCut g < p.2 → g (w,p.1,p.2) = true := by
    have he := a.high
    rw [Measure.volume_eq_prod] at he
    exact Measure.ae_ae_of_ae_prod he
  obtain ⟨w,hw,he⟩ := pick hl hh
  have hu := hw.1
  filter_upwards [ae_fwd he] with ξ hξ hx
  apply integral_eq_zero_of_ae
  rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hξ] with z hz h
  exact indicator_of_notMem (show (ξ,z)∉{p | inDeg g p ≤ l} from
    fun h₀ => cut_high (flipOuter_alt a.pins.state.alt) h₀ hw.2 (hz hu hx.2 h.1)) _

lemma band_central (hξ : ξ < lowerCut g) (hz : z < σ l) :
    centralTrace g l (ξ,z) = 1 := by
  have he : threshold g (ξ,z) ≤ cEdge g r :=
    (threshold_le_upperTrace _ _ (hz.trans_le (σ l).2.2)).trans (a.bound hξ).le
  exact indicator_of_mem (show (ξ,z)∈{p | threshold g p < σ l} from he.trans_lt hl) _

lemma band_last (hξ : ξ < lowerCut g) (hz : lowerCut (flipOuter g) < z) :
    outgoingTrace g l (z,ξ) = 0 := by
  obtain ⟨w,hw,he⟩ := pick hl (a.upper)
  exact indicator_of_notMem (show (z,ξ)∉{p | outDeg g p ≤ l} from fun h =>
    cut_high a.pins.state.alt h hw.2 (he hw.1 ξ hξ z ((lowerCut _).2.1.trans_lt hz))) _

lemma last_pin : ∀ᵐ y:I, lowerCut g < y →
    (∫ ξ in Strip.band g, outgoingTrace g l (ξ,y)) = q g-t g-exc g y := by
  have he := ae_rev (ae_after (a.exterior))
  filter_upwards [he] with y hy hw
  let S := {z | z∈Strip.band g ∧ y<upperTrace g z}
  have hm : MeasurableSet S := measurableSet_Ioo.inter
    (measurableSet_lt measurable_const (upperTrace_mono a.pins.state.alt).measurable.subtype_val)
  have heq : (∫ ξ in Strip.band g, outgoingTrace g l (ξ,y)) =
      ∫ ξ in Strip.band g, (1-S.indicator (1:I→ℝ) ξ) := by
    apply integral_congr_ae
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hy] with ξ hξ hx
    by_cases h : outDeg g (ξ,y) ≤ l
    · obtain ⟨w,h₁,h₂⟩ := pick hl hξ
      have hh : ξ ∉ S := fun hz => cut_high a.pins.state.alt h h₁.2 ((h₂ hx.2 h₁.1).mpr hz.2)
      rw [outgoingTrace,indicator_of_mem (show (ξ,y)∈{p | outDeg g p ≤ l} from h),
        indicator_of_notMem hh,sub_zero];rfl
    obtain ⟨z,hz,hz'⟩ := cut_low (lt_of_not_ge h)
    obtain ⟨w,h₁,h₂⟩ := pick (max_lt hl hz) hξ
    have h₃ := max_lt_iff.mp h₁.1
    have hh : ξ ∈ S := ⟨hx,(h₂ hx.2 h₃.1).mp
      (Bool.le_iff_imp.mp (a.pins.state.alt le_rfl le_rfl h₃.2.le) hz')⟩
    rw [outgoingTrace,indicator_of_notMem (show (ξ,y)∉{p | outDeg g p ≤ l} from h),
      indicator_of_mem hh,Pi.one_apply,sub_self]
  rw [heq,integral_sub (integrable_const _) (Bounded.one.indicator hm).int.integrableOn,
    setIntegral_const,smul_eq_mul,mul_one,a.mass,
    integral_indicator_one hm,measureReal_def,Measure.restrict_apply hm,
    inter_eq_self_of_subset_left (show S ⊆ Strip.band g from fun _ h => h.1),
    exc_band a hw];rfl

#print axioms prior_pin
#print axioms last_pin

lemma prior_price (hy : y ∈ J g l) :
    ∀ᵐ x:I, q g-t g-exc g x ≤ backward g (σ l) (x,y) := by
  filter_upwards [P₁_bound a] with x hx
  have hc := (a.qedge).trans hl
  have hi := ((U_bd a.pins.state.meas).comp (measurable_id.prodMk
    (measurable_const (a:=(x,y))))).int
  have he : (∫ z in Strip.band g, Large.U g (z,x,y)) ≤ backward g (σ l) (x,y) :=
    setIntegral_mono_set hi.integrableOn (Eventually.of_forall fun _ => U_nn g _)
      (Eventually.of_forall fun _ h => ⟨h.1,h.2.trans hc⟩)
  have he' : (∫ z in Strip.band g, Large.U g (z,x,y)) = q g-t g-P₁ g x y := by
    unfold Large.U P₁ Hessian.W
    have hi : Integrable (fun z => bits g (z,x,y)) volume :=
      ((Collapse.bbits a.pins.state.meas).comp (measurable_id.prodMk measurable_const)).int
    rw [integral_sub (integrable_const _) hi.integrableOn,
      setIntegral_const,smul_eq_mul,mul_one,a.mass]
  exact (sub_le_sub_left (hx y (hy.2.trans_le (σ l).2.2)) _).trans (he'.symm.trans_le he)

lemma charge (hy : y ∈ J g l) :
    (q g-t g)*kLength g l y - min (WeightedLayer.total g) ((q g-t g)*kLength g l y) ≤
      col (small g) (σ l) (Bwd g l) y := by
  let d := q g-t g
  let V := fun x => outgoingTrace g l (x,y)
  let H := fun x => Bwd g l (x,y)
  have hi : Bounded V := (outgoing_bd a.pins.state.meas l).comp
    (measurable_id.prodMk measurable_const)
  have hh : Bounded H := (Bwd_bd a.pins.state.meas l).comp
    (measurable_id.prodMk measurable_const)
  have he : (∫ x in J g l, d*V x-exc g x) ≤ ∫ x in J g l, H x := by
    apply setIntegral_mono_on_ae (((hi.int.const_mul d).sub (exc_int g)).integrableOn)
      hh.int.integrableOn measurableSet_Ioo
    filter_upwards [prior_price a hl hy] with x hx _
    have hb : V x ∈ Icc (0:ℝ) 1 := ind_box _ _
    change d*V x-exc g x ≤ V x * backward g (σ l) (x,y)
    unfold d
    linarith only [mul_le_mul_of_nonneg_left hx hb.1,
      mul_le_of_le_one_left (show 0 ≤ exc g x from measureReal_nonneg) hb.2]
  rw [integral_sub (hi.int.const_mul d).integrableOn (exc_int g).integrableOn,
    integral_const_mul,price_mass a hl.le] at he
  have hn : ∀ x, 0 ≤ H x := fun _ => Bwd_nn _ _ _
  have hs : (∫ x in J g l, H x) ≤ ∫ x in domain g l, H x :=
    setIntegral_mono_set hh.int.integrableOn (Eventually.of_forall hn)
      (Eventually.of_forall fun _ h => ⟨a.pins.order.le.trans_lt h.1,h.2⟩)
  rcases le_total (WeightedLayer.total g) ((q g-t g)*kLength g l y) with h|h
  · rw [min_eq_left h]
    exact he.trans hs
  rw [min_eq_right h,sub_self]
  exact integral_nonneg hn

#print axioms charge


end Colouring.Continuum.Residual.Arms.Step
