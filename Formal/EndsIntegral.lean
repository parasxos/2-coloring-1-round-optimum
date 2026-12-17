module

public import EndsCount

@[expose] public section


/-! P14. Integrate first over the three marked ranks. Each of the
eight choices has the same product mass, including for a short class. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Ends
open Collapse Hessian
variable {f : Rule} {s m : I}

lemma mark_int (s : I) : (∫ x, mark s x) = 2*(s:ℝ) := by
  erw [show mark s = fun x => (Iio s).indicator (1 : I→ℝ) x +
      (Ioi (σ s)).indicator (1 : I→ℝ) x from rfl,integral_add
      ((integrable_const _).indicator measurableSet_Iio) ((integrable_const _).indicator measurableSet_Ioi),
    integral_indicator_one measurableSet_Iio,integral_indicator_one measurableSet_Ioi,massIio,
    measureReal_def,unitInterval.volume_Ioi,ENNReal.toReal_ofReal (sub_nonneg.mpr (σ s).2.2)]
  change (s:ℝ)+(1-(1-(s:ℝ))) = _
  ring

lemma mark_cases (hs : s ≤ σ s) (x : I) : mark s x = 0 ∨ mark s x = 1 := by
  by_cases k : x < s
  · have l := (k.trans_le hs).not_gt
    simp [mark,indicator,k,l]
  by_cases l : σ s < x <;> simp [mark,indicator,k,l]

lemma sum_bool (hs : s ≤ σ s) (g : Bool → ℝ) :
    (∫ x, mark s x*g (tag s x)) = (s:ℝ)*(g false+g true) := by
  have he : (fun x => mark s x*g (tag s x)) =
      fun x => (Iio s).indicator (fun _ => g false) x +
        (Ioi (σ s)).indicator (fun _ => g true) x := by
    funext x
    by_cases k : x < s
    · have l := (k.trans_le hs).not_gt
      simp [indicator,mark,tag,k,l]
    by_cases l : σ s < x <;> simp [indicator,mark,tag,k,l]
  rw [he,integral_add ((integrable_const _).indicator measurableSet_Iio)
    ((integrable_const _).indicator measurableSet_Ioi),integral_indicator measurableSet_Iio,
    integral_indicator measurableSet_Ioi,setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,
    massIio,measureReal_def,unitInterval.volume_Ioi,ENNReal.toReal_ofReal (sub_nonneg.mpr (σ s).2.2)]
  change (s:ℝ)*_+(1-(1-(s:ℝ)))*_ = _
  ring

lemma sum_tags (hs : s ≤ σ s) (g : Bool → Bool → Bool → ℝ) :
    (∫ i, mark s i * (∫ j, mark s j * (∫ k, mark s k*g (tag s i) (tag s j) (tag s k)))) =
      (s:ℝ)^3 * all₈ g := by
  have double (b : Bool) : (∫ j, mark s j * (∫ k, mark s k*g b (tag s j) (tag s k))) =
      (s:ℝ) * ((s:ℝ)*(g b false false+g b false true)+(s:ℝ)*(g b true false+g b true true)) := by
    rw [sum_bool hs (fun j => ∫ k, mark s k * g b j (tag s k)),sum_bool hs,sum_bool hs]
  rw [sum_bool hs (fun i => ∫ j, mark s j*(∫ k, mark s k*g i (tag s j) (tag s k))),
    double,double,all₈]
  ring

lemma weighted {u : T → ℝ} (hi : Bounded u) (s : I) :
    (∫ p : T, mark s p.1*(mark s p.2.1*(mark s p.2.2*u p))) =
      ∫ a, mark s a*(∫ b, mark s b*(∫ c, mark s c*u (a,b,c))) := by
  have w := mark_bd s
  have he : Bounded (fun p:T => mark s p.1*(mark s p.2.1*(mark s p.2.2*u p))) :=
    (w.comp measurable_fst).mul ((w.comp measurable_snd.fst).mul ((w.comp measurable_snd.snd).mul hi))
  rw [Measure.volume_eq_prod,integral_prod _ he.int]
  apply integral_congr_ae
  filter_upwards with a
  have hh : Bounded (fun p : I × I => mark s p.1*(mark s p.2*u (a,p))) :=
    (w.comp measurable_fst).mul ((w.comp measurable_snd).mul
      (hi.comp (measurable_const.prodMk measurable_id)))
  simp only [integral_const_mul]
  erw [Measure.volume_eq_prod,integral_prod _ hh.int]
  simp only [integral_const_mul]

lemma inserts_bd (hf : Measurable f) :
    Bounded (fun p:Tree.Quad => inserts f p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have h := pay_bd hf
  unfold inserts
  apply Bounded.add
  · apply Bounded.add
    · apply Bounded.add h
      exact h.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))
    exact h.comp (by fun_prop)
  exact h.comp (by fun_prop)

namespace Pins
variable (h : Pins f s m)
include h

theorem triple_int :
    ∀ᵐ x, (∫ p:T, mark s p.1*(mark s p.2.1*(mark s p.2.2*
      inserts f x p.1 p.2.1 p.2.2))) = (s:ℝ)^3*(12-32*value f) := by
  have hp := h.insert_eq
  rw [Measure.volume_eq_prod] at hp
  filter_upwards [Measure.ae_ae_of_ae_prod hp] with x hx
  have hs := h.sm.trans h.ms
  have ho : Bounded (fun p:T => inserts f x p.1 p.2.1 p.2.2) :=
    (inserts_bd h.sel.meas).comp (measurable_const.prodMk measurable_id)
  rw [weighted ho,← h.all_scores x,← sum_tags hs]
  rw [Measure.volume_eq_prod] at hx
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hx] with a ha
  by_cases ea : mark s a = 0
  · rw [ea,zero_mul,zero_mul]
  congr 1
  rw [Measure.volume_eq_prod] at ha
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod ha] with b hb
  by_cases eb : mark s b = 0
  · rw [eb,zero_mul,zero_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [hb] with c hc
  by_cases ec : mark s c = 0
  · rw [ec,zero_mul,zero_mul]
  exact congrArg (mark s c * ·) (hc ea eb ec)

#print axioms triple_int
end Pins
end Colouring.Continuum.Ends
