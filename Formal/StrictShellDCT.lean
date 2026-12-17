module

public import StrictShellPrice

@[expose] public section


/-! A07. Bounded convergence of the signed marker payoffs on fixed open intervals. -/
open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}


namespace ShellLimit
structure Conv {α : Type} [MeasureSpace α] (S : Set α) (F : ℕ → α → ℝ) (H : α → ℝ) : Prop where
  bd : ∀ n, Bounded (F n)
  ub : ∃ c:ℝ, ∀ n x, |F n x| ≤ c
  lim : ∀ᵐ x, x∈S → Tendsto (fun n => F n x) atTop (𝓝 (H x))

namespace Conv
variable {α : Type} [MeasureSpace α] {S : Set α} {F G : ℕ → α → ℝ} {H K : α → ℝ}

lemma fixed (S : Set α) (h : Bounded H) : Conv S (fun _ => H) H := by
  obtain ⟨c,hc⟩ := h.bound
  exact ⟨fun _ => h,⟨c,fun _ => hc⟩,Eventually.of_forall fun _ _ => tendsto_const_nhds⟩

lemma const (S : Set α) (c : ℝ) : Conv S (fun _ _ => c) (fun _ => c) := fixed S (Bounded.const c)

lemma sub (b : Conv S F H) (d : Conv S G K) :
    Conv S (fun n x => F n x-G n x) (fun x => H x-K x) := by
  obtain ⟨c,hc⟩ := b.ub
  obtain ⟨k,hk⟩ := d.ub
  exact ⟨fun n => (b.bd n).sub (d.bd n),⟨c+k,fun n x => (abs_sub ..).trans
    (add_le_add (hc n x) (hk n x))⟩,
    (b.lim.and d.lim).mono fun _ h h' => (h.1 h').sub (h.2 h')⟩

lemma add (b : Conv S F H) (d : Conv S G K) :
    Conv S (fun n x => F n x+G n x) (fun x => H x+K x) := by
  obtain ⟨c,hc⟩ := b.ub
  obtain ⟨k,hk⟩ := d.ub
  exact ⟨fun n => (b.bd n).add (d.bd n),⟨c+k,fun n x => (abs_add_le ..).trans
    (add_le_add (hc n x) (hk n x))⟩,
    (b.lim.and d.lim).mono fun _ h h' => (h.1 h').add (h.2 h')⟩

lemma mul (b : Conv S F H) (d : Conv S G K) :
    Conv S (fun n x => F n x*G n x) (fun x => H x*K x) := by
  obtain ⟨c,hc⟩ := b.ub
  obtain ⟨k,hk⟩ := d.ub
  exact ⟨fun n => (b.bd n).mul (d.bd n),⟨c*k,fun n x => (abs_mul ..).trans_le
    (mul_le_mul (hc n x) (hk n x) (abs_nonneg _) ((abs_nonneg _).trans (hc n x)))⟩,
    (b.lim.and d.lim).mono fun _ h h' => (h.1 h').mul (h.2 h')⟩

lemma indicator {U : Set α} (b : Conv S F H) (h : MeasurableSet U) :
    Conv S (fun n => U.indicator (F n)) (U.indicator H) := by
  obtain ⟨c,hc⟩ := b.ub
  refine ⟨fun n => (b.bd n).indicator h,⟨c,fun n x => ?_⟩,?_⟩
  · by_cases hx : x∈U
    · rw [indicator_of_mem hx]
      exact hc n x
    rw [indicator_of_notMem hx,abs_zero]
    exact (abs_nonneg _).trans (hc n x)
  filter_upwards [b.lim] with x hx h'
  by_cases hu : x∈U
  · simp only [indicator_of_mem hu]
    exact hx h'
  simp only [indicator_of_notMem hu]
  exact tendsto_const_nhds

lemma integral [IsFiniteMeasure (volume : Measure α)] (b : Conv S F H) (hS : MeasurableSet S) :
    Tendsto (fun n => ∫ x in S, F n x) atTop (𝓝 (∫ x in S, H x)) := by
  obtain ⟨c,hc⟩ := b.ub
  apply tendsto_integral_of_dominated_convergence (fun _ => c)
  · exact fun n => (b.bd n).meas.aestronglyMeasurable
  · exact integrable_const _
  · exact fun n => Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hc n x)
  exact (ae_restrict_iff' hS).mpr b.lim

variable {U : Set I} {V : ℕ → I → ℝ} {W : I → ℝ} {P : ℕ → Pair → ℝ} {Q : Pair → ℝ}

lemma fst (b : Conv U V W) : Conv (U ×ˢ U) (fun n p => V n p.1) (fun p => W p.1) := by
  obtain ⟨c,hc⟩ := b.ub
  exact ⟨fun n => (b.bd n).comp measurable_fst,⟨c,fun n x => hc n x.1⟩,
    (measurePreserving_fst.quasiMeasurePreserving.ae b.lim).mono fun _ hx h => hx h.1⟩

lemma snd (b : Conv U V W) : Conv (U ×ˢ U) (fun n p => V n p.2) (fun p => W p.2) := by
  obtain ⟨c,hc⟩ := b.ub
  exact ⟨fun n => (b.bd n).comp measurable_snd,⟨c,fun n x => hc n x.2⟩,
    (measurePreserving_snd.quasiMeasurePreserving.ae b.lim).mono fun _ hx h => hx h.2⟩

lemma swap (b : Conv (U ×ˢ U) P Q) :
    Conv (U ×ˢ U) (fun n (p:Pair) => P n p.swap) (fun p => Q p.swap) := by
  obtain ⟨c,hc⟩ := b.ub
  have he : MeasurePreserving (Prod.swap:Pair→Pair) volume volume :=
    Measure.measurePreserving_swap
  exact ⟨fun n => (b.bd n).comp measurable_swap,⟨c,fun n x => hc n x.swap⟩,
    (he.quasiMeasurePreserving.ae b.lim).mono fun _ hx h => hx ⟨h.2,h.1⟩⟩

lemma row {S : Set I} (b : Conv (S ×ˢ Ioo i j) P Q) :
    Conv S (fun n => Strip.row i j (P n)) (Strip.row i j Q) := by
  obtain ⟨c,hc⟩ := b.ub
  refine ⟨fun n => row_bd (b.bd n) i j,⟨c,?_⟩,?_⟩
  · intro n x
    have hc' := (abs_nonneg _).trans (hc n (x,x))
    rw [Strip.row,← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    apply (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (integrable_const c) (Eventually.of_forall fun y =>
        (Real.norm_eq_abs _).trans_le (hc n (x,y)))).trans
    rw [setIntegral_const,smul_eq_mul]
    exact mul_le_of_le_one_left hc' measureReal_le_one
  filter_upwards [ae_fwd b.lim] with x hx hs
  have bb : Conv (Ioo i j) (fun n y => P n (x,y)) (fun y => Q (x,y)) :=
    ⟨fun n => (b.bd n).comp (measurable_const.prodMk measurable_id),
      ⟨c,fun n y => hc n (x,y)⟩,hx.mono fun _ hy hu => hy ⟨hs,hu⟩⟩
  exact bb.integral measurableSet_Ioo

end Conv
#print axioms Conv.row
end ShellLimit

end Colouring.Continuum.Strip
