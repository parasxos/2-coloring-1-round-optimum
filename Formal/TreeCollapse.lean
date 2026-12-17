module

public import SharpOrdered
public import TreeRefinedCharge

@[expose] public section


/-!
F03. Bounded signed densities and the two operations of integrating
the unshared input of a collision. All integrations in this file
use the original Lebesgue law.
-/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Collapse
open Colouring.Tree

structure Bounded {X : Type} [MeasurableSpace X] (g : X → ℝ) : Prop where
  meas : Measurable g
  bound : ∃ c : ℝ, ∀ x, |g x| ≤ c

namespace Bounded
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
variable {g h : X → ℝ}

lemma int {X : Type} [MeasureSpace X] [IsFiniteMeasure (volume : Measure X)]
    {g : X → ℝ} (hg : Bounded g) : Integrable g volume := by
  obtain ⟨c,hc⟩ := hg.bound
  exact Integrable.of_bound hg.meas.aestronglyMeasurable c
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hc x))

lemma const (c : ℝ) : Bounded (fun _ : X => c) :=
  ⟨measurable_const, |c|, fun _ => le_rfl⟩

lemma one : Bounded (1 : X → ℝ) := const 1

lemma unit (hm : Measurable g) (h : ∀ x, g x ∈ Icc (0:ℝ) 1) : Bounded g :=
  ⟨hm,1,fun x => (abs_of_nonneg (h x).1).trans_le (h x).2⟩

lemma comp (hg : Bounded g) {v : Y → X} (hv : Measurable v) : Bounded (fun x => g (v x)) := by
  obtain ⟨c,hc⟩ := hg.bound
  exact ⟨hg.meas.comp hv,c,fun _ => hc _⟩

lemma add (hg : Bounded g) (hh : Bounded h) : Bounded (fun x => g x + h x) := by
  obtain ⟨c,hc⟩ := hg.bound
  obtain ⟨d,hd⟩ := hh.bound
  exact ⟨hg.meas.add hh.meas,c+d,fun x => (abs_add_le ..).trans (add_le_add (hc x) (hd x))⟩

lemma sub (hg : Bounded g) (hh : Bounded h) : Bounded (fun x => g x - h x) := by
  obtain ⟨c,hc⟩ := hg.bound
  obtain ⟨d,hd⟩ := hh.bound
  exact ⟨hg.meas.sub hh.meas,c+d,fun x => (abs_sub ..).trans (add_le_add (hc x) (hd x))⟩

lemma mul (hg : Bounded g) (hh : Bounded h) : Bounded (fun x => g x * h x) := by
  obtain ⟨c,hc⟩ := hg.bound
  obtain ⟨d,hd⟩ := hh.bound
  exact ⟨hg.meas.mul hh.meas,c*d,fun x => (abs_mul ..).trans_le
    (mul_le_mul (hc x) (hd x) (abs_nonneg _) ((abs_nonneg _).trans (hc x)))⟩

lemma indicator (hg : Bounded g) {S : Set X} (hs : MeasurableSet S) :
    Bounded (S.indicator g) := by
  obtain ⟨c,hc⟩ := hg.bound
  refine ⟨hg.meas.indicator hs,c,fun x => ?_⟩
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    exact hc x
  rw [indicator_of_notMem hx,abs_zero]
  exact (abs_nonneg _).trans (hc x)

lemma row {X : Type} [MeasurableSpace X] {g : X × I → ℝ} (hg : Bounded g) :
    Bounded (fun x => ∫ y, g (x,y)) := by
  obtain ⟨c,hc⟩ := hg.bound
  refine ⟨hg.meas.stronglyMeasurable.integral_prod_right'.measurable,c,?_⟩
  intro x
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (integrable_const c) (Eventually.of_forall fun y =>
      (Real.norm_eq_abs _).trans_le (hc (x,y)))).trans
  simp

end Bounded

variable {f : Rule}

lemma bbits (hf : Measurable f) : Bounded (bits f) :=
  Bounded.unit (bits_meas hf) (bits_bounds f)

abbrev n (f : Rule) := Tree.incoming (event f)
abbrev Y (f : Rule) := Tree.outgoing (event f)

lemma bn (hf : Measurable f) : Bounded (n f) :=
  Bounded.unit (incoming_meas (event_meas hf)) (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)

lemma byOut (hf : Measurable f) : Bounded (Y f) :=
  bn (flipOuter_meas hf) |>.comp measurable_swap

lemma int_in (hf : Measurable f) (p : I × I) : (∫ z, bits f (z,p)) = n f p :=
  integral_indicator_one ((event_meas hf).preimage (measurable_id.prodMk measurable_const))

lemma int_out (hf : Measurable f) (p : I × I) : (∫ z, bits f (p.1,p.2,z)) = Y f p :=
  integral_indicator_one ((event_meas hf).preimage
    (measurable_const.prodMk (measurable_const.prodMk measurable_id)))

def coll (f : Rule) (p : Tree.Quad) := bits f (left p) * bits f p.2

lemma bcoll (hf : Measurable f) : Bounded (coll f) :=
  ((bbits hf).comp left_meas).mul ((bbits hf).comp measurable_snd)

lemma incoming_cost (hf : Measurable f) {g : T → ℝ} (hg : Bounded g) :
    (∫ p : Tree.Quad, g p.2 * coll f p) = ∫ x, g x * bits f x * n f (x.1,x.2.1) := by
  rw [Measure.volume_eq_prod,integral_prod_symm _ (((hg.comp measurable_snd).mul (bcoll hf)).int)]
  apply integral_congr_ae
  filter_upwards with x
  rw [← int_in hf,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  change g x*(bits f (z,x.1,x.2.1)*bits f x) = _
  ring

lemma outgoing_cost (hf : Measurable f) {g : T → ℝ} (hg : Bounded g) :
    (∫ p : Tree.Quad, g (left p) * coll f p) = ∫ x, g x * bits f x * Y f x.2 := by
  let G := fun p : Tree.Quad => g p.2 * (bits f p.2 * bits f (p.2.2.1,p.2.2.2,p.1))
  have hG : Bounded G := (hg.comp measurable_snd).mul (((bbits hf).comp measurable_snd).mul
    ((bbits hf).comp (measurable_snd.snd.fst.prodMk (measurable_snd.snd.snd.prodMk measurable_fst))))
  change (∫ p, G (rot p)) = _
  rw [← integral_map rot_pres.aemeasurable hG.meas.aestronglyMeasurable,rot_pres.map_eq,
    Measure.volume_eq_prod,integral_prod_symm _ hG.int]
  apply integral_congr_ae
  filter_upwards with x
  rw [← int_out hf,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  change g x*(bits f x*bits f (x.2.1,x.2.2,z)) = _
  ring

end Colouring.Continuum.Collapse
