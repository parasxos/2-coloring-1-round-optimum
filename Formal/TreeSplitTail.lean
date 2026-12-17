module

public import TreeSplitValue
public import SharpKernelTransfer

@[expose] public section


/-! A09. Exterior section charges with a bounded change of the law.
Layer cake converts each integrated charge into a weighted low area. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip.Split
open ZPlateau Colouring.Tree
open Collapse (Bounded bbits)

variable {f g h k : Rule} {e X s m l β r d : I} {w : I → ℝ} {Y Z : Set I}

def tail (g : Rule) (w : I → ℝ) (x : I) :=
  ∫ z in Iio (lowerCut g), (Iio (upperTrace g z)).indicator (fun _ => w z) x

def upper (g : Rule) (w : I → ℝ) := ∫ z in Ioi (lowerCut g), w z
def base (g : Rule) (w : I → ℝ) := (∫ z, w z)-upper g w-upper (flipOuter g) w
def adjust (g : Rule) (r d : I) (w : I → ℝ) :=
  (∫ x in Ioo (lowerCut (flipOuter g)) d, w x*(base g w-tail (flipOuter g) w x)) -
  (∫ x in Ioo (lowerCut g) r, w x*(base g w-tail g w x))

lemma tail_bd (ha : Alternating g) (hw : Bounded w) : Bounded (tail g w) := by
  let S : Set Pair := {p | p.2 < lowerCut g ∧ p.1 < upperTrace g p.2}
  have hu : MeasurableSet {p : Pair | p.1 < upperTrace g p.2} :=
    measurableSet_lt measurable_fst ((upperTrace_mono ha).measurable.comp measurable_snd)
  have hm : MeasurableSet S := (show MeasurableSet {p : Pair | p.2 < lowerCut g} from
    measurableSet_lt measurable_snd measurable_const).inter hu
  have he : tail g w = fun x => ∫ z, S.indicator (fun p => w p.2) (x,z) := by
    funext x
    rw [tail,← integral_indicator measurableSet_Iio]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z < lowerCut g <;> simp [S,indicator,hz]
  rw [he]
  exact ((hw.comp measurable_snd).indicator hm).row

lemma tail_count (a : FlatLow g s) (hw : Bounded w) {c : ℝ} (hr : σ s ≤ r)
    (hc : ∀ z, z < lowerCut g → ∀ x, lowerCut g < x → x < upperTrace g z → w x = c) :
    (∫ x in Ioo (lowerCut g) r, w x * tail g w x) =
    ∫ z in Iio (lowerCut g), w z * (c*width g z) := by
  let S : Set Pair := {p | p.1 < upperTrace g p.2}
  have hm : MeasurableSet S :=
    measurableSet_lt measurable_fst ((upperTrace_mono a.alt).measurable.comp measurable_snd)
  let F : Pair → ℝ := fun p => w p.1*S.indicator (fun v => w v.2) p
  have hb : Bounded F := (hw.comp measurable_fst).mul ((hw.comp measurable_snd).indicator hm)
  have he : (∫ x in Ioo (lowerCut g) r, w x * tail g w x) =
      ∫ x in Ioo (lowerCut g) r, ∫ z in Iio (lowerCut g), F (x,z) := by
    apply integral_congr_ae
    filter_upwards with x
    rw [tail,← integral_const_mul]
    rfl
  have hi : Integrable (fun p : Pair => F (p.1,p.2))
      ((volume.restrict (Ioo (lowerCut g) r)).prod (volume.restrict (Iio (lowerCut g)))) := by
    obtain ⟨C,hC⟩ := hb.bound
    exact Integrable.of_bound hb.meas.aestronglyMeasurable C
      (Eventually.of_forall fun p => (Real.norm_eq_abs _).trans_le (hC p))
  rw [he,integral_integral_swap hi]
  apply setIntegral_congr_ae measurableSet_Iio
  filter_upwards [width_trace a.meas a.alt a.opt,volume.ae_ne (0:I)] with z hz hn h
  have h₀ := lowerCut_le_upperTrace g (lt_of_le_of_ne z.2.1 hn.symm)
  have h₁ : upperTrace g z ≤ r := (show upperTrace g z ≤ σ (lowerCut (flipOuter g))
    from a.cap _ h).trans ((unitInterval.symm_le_symm.mpr a.leR).trans hr)
  have h₂ : (∫ x in Ioo (lowerCut g) r, F (x,z)) =
      ∫ x in Ioo (lowerCut g) r,
        (Ioo (lowerCut g) (upperTrace g z)).indicator (fun _ => w z*c) x := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    by_cases hx' : x < upperTrace g z
    · simp [F,S,indicator,hx',hx.1,hc z h x hx.1 hx',mul_comm]
    simp [F,S,indicator,hx']
  rw [h₂,setIntegral_indicator measurableSet_Ioo,inter_eq_self_of_subset_right
    (Ioo_subset_Ioo le_rfl h₁),setIntegral_const,smul_eq_mul,massIoo h₀,hz h,q]
  ring

lemma adjust_form (a : FlatLow g s) (hw : Bounded w) {c : ℝ} (hr : σ s ≤ r)
    (hc : ∀ z, z < lowerCut g → ∀ x, lowerCut g < x → x < upperTrace g z → w x = c) (k : ℝ) :
    (∫ x in Ioo (lowerCut g) r, w x*(k-tail g w x)) =
    (∫ x in Ioo (lowerCut g) r, w x)*k -
      ∫ z in Iio (lowerCut g), w z * (c*width g z) := by
  simp_rw [mul_sub]
  rw [integral_sub (hw.int.mul_const k).integrableOn (hw.mul (tail_bd a.alt hw)).int.integrableOn,
    integral_mul_const,tail_count a hw hr hc]

#print axioms adjust_form
end Colouring.Continuum.Strip.Split
