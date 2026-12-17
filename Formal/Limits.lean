module

public import Bottom

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

lemma partial_bound {f : I → ℝ} (hf : Measurable f) (h : ∀ x, f x ∈ Icc (0:ℝ) 1) (t : I) :
    (∫ x in Ioi t, f x) ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun x => (h x).1),?_⟩
  have hi : Integrable f (volume.restrict (Ioi t)) :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (h x).1]; exact (h x).2)
  apply (integral_mono hi (integrable_const 1) (fun x => (h x).2)).trans
  rw [setIntegral_const,smul_eq_mul,mul_one]
  exact measureReal_le_one

variable {t : ℕ → I}

lemma moving (ht : Tendsto t atTop (𝓝 0)) {f : ℕ → I → ℝ} {g : I → ℝ}
    (hf : ∀ n, Measurable (f n)) (h : ∀ n x, f n x ∈ Icc (0:ℝ) 1)
    (hl : ∀ x : I, 0 < x → Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x in Ioi (t n), f n x) atTop (𝓝 (∫ x, g x)) := by
  simp_rw [← integral_indicator measurableSet_Ioi]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => ((hf n).indicator measurableSet_Ioi).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    filter_upwards with x
    by_cases hx : x ∈ Ioi (t n)
    · rw [indicator_of_mem hx,Real.norm_eq_abs,abs_of_nonneg (h n x).1]
      exact (h n x).2
    · simp [hx]
  · filter_upwards [Measure.ae_ne volume (0:I)] with x hx
    have hp : (0:I) < x := lt_of_le_of_ne x.2.1 hx.symm
    apply (hl x hp).congr'
    filter_upwards [ht.eventually (gt_mem_nhds hp)] with n hn
    exact (indicator_of_mem (show x ∈ Ioi (t n) from hn) (f n)).symm

lemma moving_two (ht : Tendsto t atTop (𝓝 0)) {f : ℕ → I → I → ℝ} {g : I → I → ℝ}
    (hf : ∀ n, Measurable (Function.uncurry (f n))) (h : ∀ n x y, f n x y ∈ Icc (0:ℝ) 1)
    (hl : ∀ x y : I, 0 < x → 0 < y → Tendsto (fun n => f n x y) atTop (𝓝 (g x y))) :
    Tendsto (fun n => Sharp.square (t n) (f n)) atTop (𝓝 (∫ x, ∫ y, g x y)) := by
  have h1 (n x) : Measurable (f n x) := (hf n).comp (measurable_const.prodMk measurable_id)
  unfold Sharp.square
  apply moving ht
  · intro n
    exact (hf n).stronglyMeasurable.integral_prod_right.measurable
  · exact fun n x => partial_bound (h1 n x) (h n x) _
  · intro x hx
    exact moving ht (fun n => h1 n x) (fun n => h n x) (fun y hy => hl x y hx hy)

lemma moving_three (ht : Tendsto t atTop (𝓝 0)) {f : ℕ → I → I → I → ℝ} {g : I → I → I → ℝ}
    (hf : ∀ n, Measurable fun p : (I × I) × I => f n p.1.1 p.1.2 p.2)
    (h : ∀ n x y z, f n x y z ∈ Icc (0:ℝ) 1)
    (hl : ∀ x y z : I, 0 < x → 0 < y → 0 < z →
      Tendsto (fun n => f n x y z) atTop (𝓝 (g x y z))) :
    Tendsto (fun n => Sharp.cube (t n) (f n)) atTop (𝓝 (∫ x, ∫ y, ∫ z, g x y z)) := by
  have h1 (n x y) : Measurable (f n x y) := (hf n).comp
    ((measurable_const (a := (x,y))).prodMk measurable_id)
  apply moving_two ht (f := fun n x y => ∫ z in Ioi (t n), f n x y z)
    (g := fun x y => ∫ z, g x y z)
  · intro n
    exact (hf n).stronglyMeasurable.integral_prod_right'.measurable
  · exact fun n x y => partial_bound (h1 n x y) (h n x y) _
  · intro x y hx hy
    exact moving ht (fun n => h1 n x y) (fun n => h n x y) (fun z hz => hl x y z hx hy hz)
end Colouring.Continuum
