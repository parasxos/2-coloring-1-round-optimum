module

public import StrictFlipTrace
public import TreeArea

@[expose] public section


/-!
C06. On a zero outgoing section, the incoming degree is determined
by the inverse upper trace. This identity is integrated with weight
equal to the length of the zero section. It needs no endpoint value.
-/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open Colouring.Tree

variable {f : Rule} {τ : ℝ}

theorem out_positive_lt (hr : ∀ᵐ p : T, f p = true ↔ incident f p < τ) :
    ∀ᵐ p : I × I, (outDeg f p:ℝ) ≠ 0 → (inDeg f p:ℝ) < τ := by
  have mp : MeasurePreserving (fun p : (I × I) × I => (p.1.1,p.1.2,p.2)) volume volume :=
    volume_preserving_prodAssoc
  have h := mp.quasiMeasurePreserving.ae hr
  rw [Measure.volume_eq_prod] at h
  filter_upwards [Measure.ae_ae_of_ae_prod h] with p hp
  intro hn
  have he : volume {z | f (p.1,p.2,z) = true} ≠ 0 :=
    fun e => hn ((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr e)
  obtain ⟨z,hz,hz'⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae he (ae_restrict_of_ae hp)
  have hc : (inDeg f p:ℝ) + outDeg f (p.2,z) < τ := hz'.mp hz
  linarith only [hc,(outDeg f (p.2,z)).2.1]

lemma out_positive_of_bit (ha : Alternating f) {x y z : I} (hz : z < 1)
    (h : f (x,y,z) = true) : (outDeg f (x,y):ℝ) ≠ 0 := by
  have hs : Ioi z ⊆ {w | f (x,y,w) = true} :=
    fun _ hw => Bool.le_iff_imp.mp (ha le_rfl le_rfl (le_of_lt hw)) h
  have hh : volume.real (Ioi z) ≤ (outDeg f (x,y):ℝ) := measureReal_mono hs
  rw [measureReal_def,unitInterval.volume_Ioi, ENNReal.toReal_ofReal (sub_nonneg.mpr z.2.2)] at hh
  exact ((sub_pos.mpr (show (z:ℝ) < 1 from hz)).trans_le hh).ne'

theorem top_inverse (hf : Measurable f) (ha : Alternating f)
    (hr : ∀ᵐ p : T, f p = true ↔ incident f p < τ) :
    ∀ᵐ p : I × I, (outDeg f p:ℝ) = 0 →
      (inDeg f p:ℝ) = 1-inverseTrace f p.1 := by
  have mp : MeasurePreserving (Prod.swap : (I × I) × I → T) volume volume :=
    Measure.measurePreserving_swap
  have mp' : MeasurePreserving (fun p : (I × I) × I => (p.2,p.1.1)) volume volume :=
    ((MeasurePreserving.id volume).prod measurePreserving_fst).comp mp
  have h := (mp.quasiMeasurePreserving.ae hr).and
    (mp'.quasiMeasurePreserving.ae (out_positive_lt hr))
  rw [Measure.volume_eq_prod] at h
  have hy : MeasurePreserving (Prod.snd : I × I → I) volume volume := measurePreserving_snd
  have hx : MeasurePreserving (Prod.fst : I × I → I) volume volume := measurePreserving_fst
  filter_upwards [Measure.ae_ae_of_ae_prod h,
    hy.quasiMeasurePreserving.ae (volume.ae_ne (1:I)),
    hx.quasiMeasurePreserving.ae (inverseD_ae ha)] with p hp hy he
  intro hd
  have hm : MeasurableSet {z | (outDeg f (z,p.1):ℝ) = 0} :=
    measurableSet_eq_fun ((outDeg_meas hf).subtype_val.comp (measurable_id.prodMk measurable_const))
      measurable_const
  have hi : {z | f (z,p) = true} =ᵐ[volume] {z | (outDeg f (z,p.1):ℝ) = 0}ᶜ := by
    filter_upwards [hp] with z hz
    change f (z,p) = true ↔ (outDeg f (z,p.1):ℝ) ≠ 0
    refine ⟨out_positive_of_bit ha (lt_of_le_of_ne (show p.2 ≤ (1:I) from p.2.2.2) hy),?_⟩
    intro hn
    apply hz.1.mpr
    change (inDeg f (z,p.1):ℝ) + outDeg f p < τ
    rw [hd,add_zero]
    exact hz.2 hn
  change volume.real {z | f (z,p) = true} = _
  rw [measureReal_congr hi,measureReal_compl hm,probReal_univ]
  exact congrArg (1 - ·) he

def tailWidth (f : Rule) (x : I) := 1-(upperTrace f x:ℝ)

theorem top_hinge (hf : Measurable f) (ha : Alternating f)
    (hr : ∀ᵐ p : T, f p = true ↔ incident f p < τ) :
    hingeIn τ (event f) = ∫ x, tailWidth f x * max (1-τ-inverseTrace f x) 0 := by
  let G := fun p : I × I => max ((inDeg f p:ℝ)-τ) 0
  have him : Integrable (fun p : I × I => (inDeg f p:ℝ)) volume := by
    refine Integrable.of_bound (inDeg_meas hf).subtype_val.aestronglyMeasurable 1 ?_
    filter_upwards with p
    rw [Real.norm_eq_abs,abs_of_nonneg (inDeg f p).2.1]
    exact (inDeg f p).2.2
  have hg : Integrable G volume := (him.sub (integrable_const τ)).sup (integrable_const 0)
  have hh := (top_inverse hf ha hr).and (out_positive_lt hr)
  change (∫ p, G p) = _
  rw [Measure.volume_eq_prod,integral_prod _ hg]
  rw [Measure.volume_eq_prod] at hh
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hh] with x hx
  let A := {y | (outDeg f (x,y):ℝ) = 0}
  have hm : MeasurableSet A := measurableSet_eq_fun
    ((outDeg_meas hf).subtype_val.comp (measurable_const.prodMk measurable_id)) measurable_const
  have he : ∀ᵐ y, G (x,y) = A.indicator (fun _ => max (1-τ-inverseTrace f x) 0) y := by
    filter_upwards [hx] with y hy
    by_cases h : y ∈ A
    · rw [indicator_of_mem h]
      have h' : (inDeg f (x,y):ℝ) = 1-inverseTrace f x := hy.1 h
      unfold G
      rw [h',sub_right_comm]
    rw [indicator_of_notMem h]
    exact max_eq_right (sub_nonpos.mpr (hy.2 h).le)
  rw [integral_congr_ae he,integral_indicator hm,setIntegral_const,smul_eq_mul]
  exact congrArg (· * max (1-τ-inverseTrace f x) 0) (outBand_zero ha x)

end Colouring.Continuum
#print axioms Colouring.Continuum.top_hinge
