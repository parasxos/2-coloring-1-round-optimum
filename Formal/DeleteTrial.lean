module

public import DeleteIntegrals
public import StrictP2

@[expose] public section


/-! The two test sections immediately above the two upper traces have
zero exterior cost. This comparison works also at positive price. -/
open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Removal
open Colouring.Tree

variable {f : Rule} {s : I} {τ : ℝ}

lemma free_section (ha : Alternating f) (i : I) :
    (∫ z in Ioi (upperTrace f i), Tree.outgoing (event f) (i,z)) = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro z hz
  refine measureReal_mono_null (s₂ := ({1} : Set I)) ?_ (by simp [measureReal_def])
  intro y hy
  by_contra he
  have hn : y < 1 := lt_of_le_of_ne y.2.2 he
  exact (show upperTrace f i < z from hz).not_ge
    ((threshold_of_bit ha (show f (i,z,y) = true from hy)).trans (threshold_le_upperTrace _ _ hn))

def margin (f : Rule) (τ : ℝ) (i : I) := (upperTrace f i:ℝ) - (1-τ)
def total (f : Rule) (τ : ℝ) (s : I) := ∫ i in Iic s, margin f τ i

lemma margin_int (ha : Alternating f) (τ : ℝ) : Integrable (margin f τ) volume := by
  have hm := PairStep.price_int (upperTrace_mono ha).measurable.subtype_val
    (fun x => (upperTrace f x).2)
  exact hm.sub (integrable_const _)

theorem payoff_free (hf : Measurable f) (ha : Alternating f) (ho : Optimal (2-2*τ) f) :
    ∀ᵐ p : I × I, τ^2 - margin (flipOuter f) τ p.1 * margin f τ p.2 ≤ Removal.payoff f τ p := by
  have hh := ordered_response hf ho
    (fun p => Ioi (upperTrace (flipOuter f) p.1)) (fun p => Ioi (upperTrace f p.2))
    (measurableSet_lt (α := I) ((upperTrace_mono (flipOuter_alt ha)).measurable.comp measurable_fst.fst)
      measurable_snd)
    (measurableSet_lt (α := I) ((upperTrace_mono ha).measurable.comp measurable_fst.snd) measurable_snd)
  filter_upwards [hh] with p hp
  have hl : (∫ z in Ioi (upperTrace (flipOuter f) p.1), Tree.incoming (event f) (z,p.1)) = 0 :=
    free_section (flipOuter_alt ha) p.1
  rw [hl,free_section ha,tail_len,tail_len] at hp
  refine le_trans (le_of_eq ?_) hp
  unfold margin
  ring

theorem payoff_bound (hf : Measurable f) (ha : Alternating f) (ho : Optimal (2-2*τ) f) (s : I) :
    (s:ℝ)^2*τ^2 - total (flipOuter f) τ s * total f τ s ≤
      ∫ p in block s, Removal.payoff f τ p := by
  have hl := margin_int (flipOuter_alt ha) τ
  have hr := margin_int ha τ
  have h := integral_mono_ae
    ((integrable_const (τ^2)).sub (hl.mul_prod hr)).integrableOn
    ((payoff_int hf τ).integrableOn (s := block s))
    (ae_restrict_of_ae (payoff_free hf ha ho))
  have he : (∫ p in block s, margin (flipOuter f) τ p.1 * margin f τ p.2) =
      total (flipOuter f) τ s * total f τ s := by
    rw [block,Measure.volume_eq_prod,← Measure.prod_restrict, total,total,integral_prod_mul]
  erw [integral_sub (integrable_const _) (hl.mul_prod hr).integrableOn,he,
    setIntegral_const,smul_eq_mul] at h
  have eq : volume.real (block s) = (s:ℝ)^2 := by rw [block,vprod,int_len,pow_two]
  erw [eq] at h; exact h

theorem total_at_cut (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    total f 1 (lowerCut f) = (lowerCut f:ℝ)^2 + area f := by
  let c := lowerCut f
  have e : (∫ i in Iic c, margin f 1 i) = ∫ i in Iio c, (c:ℝ) + width f i := by
    rw [← integral_indicator measurableSet_Iic,← integral_indicator measurableSet_Iio]
    apply integral_congr_ae
    filter_upwards [volume.ae_ne c,ZPlateau.width_trace hf ha h] with i hi he
    rcases hi.lt_or_gt with h|h
    · rw [indicator_of_mem (show i ∈ Iic c from h.le),indicator_of_mem (show i ∈ Iio c from h),
        he h]
      unfold margin ZPlateau.q c
      ring
    rw [indicator_of_notMem (show i ∉ Iic c from h.not_ge),
      indicator_of_notMem (show i ∉ Iio c from h.not_gt)]
  rw [total,e,integral_add (integrable_const _) (width_int hf ha).integrableOn,
      setIntegral_const,smul_eq_mul,massIio,pow_two]
  rfl

end Colouring.Continuum.Removal
#print axioms Colouring.Continuum.Removal.payoff_bound
