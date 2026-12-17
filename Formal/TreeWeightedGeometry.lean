module

public import TreeWeightedLayer
public import TreeNullTop
public import TreeDisplacement
public import SharpProjectionEdges

@[expose] public section


/-! W15. Terminal hypotheses on the original weighted residual.
All ranks and lengths here are in units of the residual interval.
The response is required for this representative, before any reset. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau

structure TerminalData (f : Rule) (c L M : I) (P : ℝ) : Prop where
  meas : Measurable f
  alt : Alternating f
  response : OneAtTies (1-(c:ℝ)) f
  left : lowerCut f ≤ L
  right : lowerCut (flipOuter f) ≤ M
  top : M < 1
  room : 1-(M:ℝ) < q f-c
  nonneg : 0 ≤ P
  bound : ∀ᵐ z, z ∈ Ioo (lowerCut f) L → tailWidth f z ≤ P
  low : ∀ᵐ z, z<c → upperTrace f z = lowerCut f
  low' : ∀ᵐ z, z<c → upperTrace (flipOuter f) z = lowerCut (flipOuter f)
  band : ∀ᵐ z, z ∈ Ioo (lowerCut (flipOuter f)) M → upperTrace (flipOuter f) z = M
  short : ∀ᵐ z, z<M → upperTrace (flipOuter f) z ≤ M
  full : ∀ᵐ z, M<z → upperTrace (flipOuter f) z = 1
  plateau : ∀ᵐ p : I × I, threshold f p = 1 ↔ L < p.1 ∧ M < p.2

variable {f : Rule} {c L M : I} {P : ℝ}

lemma split_cut {F : I → ℝ} (hi : Integrable F volume) (v : I) :
    (∫ x, F x) = (∫ x in Iio v, F x) + ∫ x in Ioi v, F x := by
  have he : (Iio v)ᶜ =ᵐ[volume] Ioi v := by
    filter_upwards [volume.ae_ne v] with y hy
    change (¬ y<v) ↔ v<y
    exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) hy.symm,fun h => not_lt.mpr (le_of_lt h)⟩
  rw [← Measure.restrict_congr_set he,integral_add_compl measurableSet_Iio hi]

lemma inverse_floor (h : ∀ᵐ z, z<c → upperTrace f z = lowerCut f) {x:I}
    (hx : lowerCut f ≤ x) : (c:ℝ) ≤ inverseTrace f x := by
  rw [← massIio c]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [h] with z hz h₀
  exact (hz h₀).trans_le hx

lemma full_layer (ha : Alternating f) (hL : lowerCut f ≤ L)
    (h : ∀ᵐ x, L<x → upperTrace f x = 1) :
    (∫ x in Ioi (lowerCut f), inverseTrace f x) =
      q f*(1-q f) - total f + ∫ z in Ioo (lowerCut f) L, tailWidth f z := by
  have e := inverse_layer ha
  have h₀ : (∫ x in Iio (lowerCut f), inverseTrace f x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero (fun _ hx => inverse_zero hx)
  have h₁ : (∫ x in Ioi L, tailWidth f x) = 0 := by
    apply integral_eq_zero_of_ae
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [h] with x hx h'
    rw [tailWidth,hx h']
    exact sub_self _
  have h₂ : (∫ x in Iio (lowerCut f), tailWidth f x) = q f*(1-q f)-total f := by
    have hh : q f*(1-q f) = ∫ _ in Iio (lowerCut f), (1-q f) := by
      rw [setIntegral_const,smul_eq_mul,massIio];rfl
    rw [hh,total,← integral_sub (integrable_const _) (rise_int ha).integrableOn]
    apply setIntegral_congr_fun measurableSet_Iio
    intro x _
    unfold tailWidth rise;ring
  rw [split_cut (inverse_integrable f) (lowerCut f),h₀,zero_add,
    split_cut (tailWidth_int ha) (lowerCut f),h₂,split_tail (tailWidth_int ha) hL,h₁,add_zero] at e
  exact e

namespace TerminalData
variable (h : TerminalData f c L M P)
include h

lemma inverse_dual {y : I} (hy : M<y) (hy' : y<1) :
    inverseTrace (flipOuter f) y = M := by
  rw [← massIio M]
  apply measureReal_congr
  filter_upwards [h.short,h.full,volume.ae_ne M] with z hz hz' hn
  refine ⟨fun he => ?_,fun he => (hz he).trans hy.le⟩
  rcases hn.lt_or_gt with h₀|h₀
  · exact h₀
  exact (hy'.not_ge ((hz' h₀).symm.trans_le he)).elim

lemma section_sign :
    ∀ᵐ x, ∀ᵐ y,
    (threshold f (x,y) = 1 ↔ L<x ∧ M<y) ∧
    (threshold f (x,y) = 1 →
      1+(c:ℝ) ≤ inverseTrace f x + inverseTrace (flipOuter f) y) ∧
    (threshold f (x,y) ≠ 1 →
      inverseTrace f x + inverseTrace (flipOuter f) y ≤ 1+(c:ℝ)) := by
  have he := h.plateau.and (OneAtTies.central_sign h.meas h.alt h.response)
  simp only [sub_sub_cancel] at he
  rw [Measure.volume_eq_prod] at he
  exact Measure.ae_ae_of_ae_prod he

lemma bounds :
    ∀ᵐ x, (x<L → inverseTrace f x ≤ (c:ℝ)+(1-M)) ∧
      (L<x → (c:ℝ)+(1-M) ≤ inverseTrace f x ∧ upperTrace f x = 1) := by
  filter_upwards [h.section_sign] with x hx
  obtain ⟨y,hy,he,h₀,h₁⟩ := high_hit h.top hx
  rw [h.inverse_dual hy.1 hy.2] at h₀ h₁
  refine ⟨fun h' => ?_,fun h' => ?_⟩
  · linarith only [h₁ (fun e => h'.not_gt (he.mp e).1)]
  have he' := he.mpr ⟨h',hy.1⟩
  exact ⟨by linarith only [h₀ he'],le_antisymm (upperTrace f x).2.2
    (he'.symm.trans_le (threshold_le_upperTrace f x hy.2))⟩

#print axioms bounds
end TerminalData
end Colouring.Continuum.WeightedLayer
