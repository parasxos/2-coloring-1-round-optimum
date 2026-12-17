module

public import SharpEdgeLayer
public import SharpTailControl
public import TreeWeightedUpper

@[expose] public section


/-! W15. Clipped layer identities on the normalized residual interval,
using only the monotone traces. These areas are defined by the
upper traces themselves, independently of any optimality premise. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau

variable {f : Rule} {L M : I}

def rise (f : Rule) (z : I) := (upperTrace f z:ℝ)-q f
def total (f : Rule) := ∫ z in Iio (lowerCut f), rise f z
def clip (f : Rule) (L : I) := ∫ z in Iio (lowerCut f), min (rise f z) ((L:ℝ)-q f)

lemma rise_int (ha : Alternating f) : Integrable (rise f) volume := by
  have he : rise f = fun z => (1-q f)-tailWidth f z := by
    funext z; unfold rise tailWidth;ring
  rw [he]
  exact (integrable_const _).sub (tailWidth_int ha)

lemma rise_pos (f : Rule) {z : I} (hz : 0<z) : 0≤rise f z :=
  sub_nonneg.mpr (lowerCut_le_upperTrace f hz)

lemma clip_bound (ha : Alternating f) (L : I) : clip f L ≤ total f := by
  exact integral_mono (((rise_int ha).inf (integrable_const _)).integrableOn)
    (rise_int ha).integrableOn fun _ => min_le_left _ _

lemma total_nonneg (f : Rule) : 0≤total f := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_of_ae (volume.ae_ne (0:I))] with z hz
  exact rise_pos f (lt_of_le_of_ne z.2.1 hz.symm)

lemma split_tail {F : I → ℝ} (hi : Integrable F volume) {v w : I} (h : v ≤ w) :
    (∫ x in Ioi v, F x) = (∫ x in Ioo v w, F x) + ∫ x in Ioi w, F x := by
  have he (r:I) : Ioc r 1 = Ioi r := by
    ext x; exact ⟨fun h => h.1,fun h => ⟨h,x.2.2⟩⟩
  rw [← he v,← he w,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo,
    split_interval hi h w.2.2]

theorem layer (ha : Alternating f) (hL : lowerCut f ≤ L)
    (hs : ∀ᵐ x, x<L → inverseTrace f x ≤ q f) :
    (∫ x in Ioo (lowerCut f) L, inverseTrace f x) = q f*((L:ℝ)-q f)-clip f L := by
  have hi := (integrable_const (q f)).inf (inverse_integrable f)
  have he := split_tail hi hL
  change (∫ x in Ioi (lowerCut f), min (lowerCut f:ℝ) (inverseTrace f x)) =
    (∫ x in Ioo (lowerCut f) L, min (q f) (inverseTrace f x)) +
    (∫ x in Ioi L, min (lowerCut f:ℝ) (inverseTrace f x)) at he
  rw [short_layer ha,short_layer ha] at he
  have hc : (∫ x in Ioo (lowerCut f) L, inverseTrace f x) =
      ∫ x in Ioo (lowerCut f) L, min (q f) (inverseTrace f x) := by
    apply setIntegral_congr_ae measurableSet_Ioo
    filter_upwards [hs] with x hx h
    exact (min_eq_right (hx h.2)).symm
  have hb (v:I) : Integrable (fun z => 1-max (v:ℝ) (upperTrace f z:ℝ)) volume := by
    refine Integrable.of_bound (measurable_const.sub
      (measurable_const.max (upperTrace_mono ha).measurable.subtype_val)).aestronglyMeasurable 1 ?_
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [max_le v.2.2 (upperTrace f z).2.2],
      sub_le_self _ (le_trans v.2.1 (le_max_left _ _))⟩
  have hc' : q f*((L:ℝ)-q f) = ∫ _ in Iio (lowerCut f), ((L:ℝ)-q f) := by
    rw [setIntegral_const,smul_eq_mul,massIio];rfl
  rw [hc,eq_sub_of_add_eq he.symm,← integral_sub (hb _).integrableOn (hb _).integrableOn,
    clip,hc']
  erw [← integral_sub (integrable_const _) (((rise_int ha).inf (integrable_const ((L:ℝ)-q f))).integrableOn)]
  apply setIntegral_congr_ae measurableSet_Iio
  filter_upwards [volume.ae_ne (0:I)] with z hz _
  have hh : (lowerCut f:ℝ) ≤ upperTrace f z := lowerCut_le_upperTrace f (lt_of_le_of_ne z.2.1 hz.symm)
  change 1-max (lowerCut f:ℝ) (upperTrace f z:ℝ) - (1-max (L:ℝ) (upperTrace f z:ℝ)) =
    ((L:ℝ)-q f) - min (rise f z) ((L:ℝ)-q f)
  rw [max_eq_right hh,rise,q,min_sub_sub_right]
  rcases le_total (upperTrace f z) L with h|h
  · rw [max_eq_left (show (upperTrace f z:ℝ) ≤ L from h),min_eq_left (show (upperTrace f z:ℝ) ≤ L from h)]
    ring
  rw [max_eq_right (show (L:ℝ) ≤ upperTrace f z from h),min_eq_right (show (L:ℝ) ≤ upperTrace f z from h)]
  ring

#print axioms layer
end Colouring.Continuum.WeightedLayer
