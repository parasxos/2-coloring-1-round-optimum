module

public import SharpLargeData
public import SharpStripHigh
public import SharpStripIncoming

@[expose] public section


/-! A12. Pins on the band, including one-sided traces at every
height strictly above the edge. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip OneFlat
open Collapse (Bounded)

variable {f g : Rule} {e X s m l y z ξ : I} (a : Endpoint f g e X s m)
  (b : FlatLow f (lowerCut (flipOuter f))) (hl : edge g < σ l)

private lemma pick {x y : I} {P : I → Prop} (h : x<y) (hp : ∀ᵐ i, P i) :
    ∃ i ∈ Ioo x y, P i := by
  have he : volume (Ioo x y) ≠ 0 := by
    rw [unitInterval.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne'
  exact Measure.exists_mem_of_measure_ne_zero_of_ae he (ae_restrict_of_ae hp)

include a hl
lemma prior_pin : ∀ᵐ ξ, ξ ∈ Strip.band g →
    (∫ z in J g l, incomingTrace g l (ξ,z)) = 0 := by
  have hh : ∀ᵐ w:I, ∀ᵐ p:Pair, 1-q g < (w:ℝ) → p.1 < lowerCut g →
      lowerCut g < p.2 → g (w,p.1,p.2) = true := by
    have he := high_fill a
    rw [Measure.volume_eq_prod] at he
    exact Measure.ae_ae_of_ae_prod he
  obtain ⟨w,hw,he⟩ := pick hl hh
  have hu : 1-q g < (w:ℝ) :=
    (sub_le_sub_left (show t g ≤ q g from a.term.sel.orient) 1).trans_lt
      (show 1-t g < (w:ℝ) from hw.1)
  filter_upwards [ae_fwd he] with ξ hξ hx
  apply integral_eq_zero_of_ae
  rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hξ] with z hz h
  exact indicator_of_notMem (show (ξ,z)∉{p | inDeg g p ≤ l} from
    fun h₀ => cut_high (flipOuter_alt a.flat.alt) h₀ hw.2 (hz hu hx.2 h.1)) _

include b
lemma band_central (hξ : ξ < lowerCut g) (hz : z < σ l) :
    centralTrace g l (ξ,z) = 1 := by
  have he : threshold g (ξ,z) ≤ edge g :=
    (threshold_le_upperTrace _ _ (hz.trans_le (σ l).2.2)).trans ((flat a b).cap _ hξ)
  exact indicator_of_mem (show (ξ,z)∈{p | threshold g p < σ l} from he.trans_lt hl) _

lemma band_last (hξ : ξ < lowerCut g) (hz : lowerCut (flipOuter g) < z) :
    outgoingTrace g l (z,ξ) = 0 := by
  obtain ⟨w,hw,he⟩ := pick hl (upper_fill a b)
  exact indicator_of_notMem (show (z,ξ)∉{p | outDeg g p ≤ l} from fun h =>
    cut_high a.flat.alt h hw.2 (he hw.1 ξ hξ z ((lowerCut _).2.1.trans_lt hz))) _

lemma last_pin : ∀ᵐ y:I, lowerCut g < y →
    (∫ ξ in Strip.band g, outgoingTrace g l (ξ,y)) = q g-t g-exc g y := by
  have he := ae_rev (ae_after (Split.exterior (flat a b) le_rfl))
  filter_upwards [he] with y hy hw
  let S := {z | z∈Strip.band g ∧ y<upperTrace g z}
  have hm : MeasurableSet S := measurableSet_Ioo.inter
    (measurableSet_lt measurable_const (upperTrace_mono a.flat.alt).measurable.subtype_val)
  have heq : (∫ ξ in Strip.band g, outgoingTrace g l (ξ,y)) =
      ∫ ξ in Strip.band g, (1-S.indicator (1:I→ℝ) ξ) := by
    apply integral_congr_ae
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hy] with ξ hξ hx
    by_cases h : outDeg g (ξ,y) ≤ l
    · obtain ⟨w,h₁,h₂⟩ := pick hl hξ
      have hh : ξ ∉ S := fun hz => cut_high a.flat.alt h h₁.2 ((h₂ hx.2 h₁.1).mpr hz.2)
      rw [outgoingTrace,indicator_of_mem (show (ξ,y)∈{p | outDeg g p ≤ l} from h),
        indicator_of_notMem hh,sub_zero];rfl
    obtain ⟨z,hz,hz'⟩ := cut_low (lt_of_not_ge h)
    obtain ⟨w,h₁,h₂⟩ := pick (max_lt hl hz) hξ
    have h₃ := max_lt_iff.mp h₁.1
    have hh : ξ ∈ S := ⟨hx,(h₂ hx.2 h₃.1).mp
      (Bool.le_iff_imp.mp (a.flat.alt le_rfl le_rfl h₃.2.le) hz')⟩
    rw [outgoingTrace,indicator_of_notMem (show (ξ,y)∉{p | outDeg g p ≤ l} from h),
      indicator_of_mem hh,Pi.one_apply,sub_self]
  rw [heq,integral_sub (integrable_const _) (Bounded.one.indicator hm).int.integrableOn,
    setIntegral_const,smul_eq_mul,mul_one,band_mass a.term.sel,
    integral_indicator_one hm,measureReal_def,Measure.restrict_apply hm,
    inter_eq_self_of_subset_left (show S ⊆ Strip.band g from fun _ h => h.1),
    exc_band a b hw];rfl

#print axioms prior_pin
#print axioms last_pin
end Colouring.Continuum.Large
