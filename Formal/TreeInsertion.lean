module

public import TreeVariation

@[expose] public section


/-!
M04. Average over the other three ranks with the inserted rank fixed in
each of the four positions. No claim is made at exceptional ranks.
-/
open MeasureTheory Set Filter
open scoped unitInterval Topology

noncomputable section
namespace Colouring.Tree

abbrev splitAt (i : Fin 4) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => I) i).symm

private lemma split_pres (i : Fin 4) : MeasurePreserving (splitAt i) volume volume :=
  MeasurePreserving.symm _ (volume_preserving_piFinSuccAbove (fun _ => I) i)

def slot (F : Continuum.Q → ℝ) (i : Fin 4) (x : I) :=
  ∫ y : Fin 3 → I, F (splitAt i (x,y))

lemma slot_int {F : Continuum.Q → ℝ} (h : Integrable F volume) (i : Fin 4) :
    Integrable (slot F i) volume := by
  have H := (split_pres i).integrable_comp_of_integrable h
  rw [Measure.volume_eq_prod] at H
  exact H.integral_prod_left

lemma slot_integral {F : Continuum.Q → ℝ} (h : Integrable F volume)
    {A : Set I} (ha : MeasurableSet A) (i : Fin 4) :
    (∫ x in A, slot F i x) = ∫ y : Continuum.Q, A.indicator 1 (y i)*F y := by
  have H := (split_pres i).integrable_comp_of_integrable h
  let G := fun p : I × (Fin 3 → I) => A.indicator (1 : I → ℝ) p.1 * F (splitAt i p)
  have hg : Integrable G volume := by
    have eq : G = (Prod.fst ⁻¹' A).indicator (F ∘ splitAt i) := by
      funext p
      by_cases hp : p.1 ∈ A <;> simp [indicator,G,hp,mem_preimage]
    rw [eq]
    exact H.indicator (ha.preimage measurable_fst)
  have he : (∫ x in A, slot F i x) = ∫ p, G p := by
    rw [← integral_indicator ha, Measure.volume_eq_prod, integral_prod G hg]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ A <;> simp [G, indicator, hx, slot]
  rw [he, ← (split_pres i).integral_comp' (fun y : Continuum.Q => A.indicator 1 (y i)*F y)]
  simp [G,splitAt,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]

/-- The sum of centered homogeneous score contributions across four
placements. The first placement contributes an unused rank to the mean
term and is included in the centering. -/
def insertion (τ : ℝ) (f : Event) (x : I) :=
  ∑ i : Fin 4, slot (field τ f) i x

theorem Best.insertion_zero {f : Event} {τ : ℝ} (h : Best τ f) (hf : MeasurableSet f) :
    insertion τ f =ᵐ[volume] 0 := by
  have hi := field_int hf τ
  have H : Integrable (insertion τ f) volume := integrable_finsetSum _ (fun i _ => slot_int hi i)
  apply H.ae_eq_zero_of_forall_setIntegral_eq_zero
  intro A ha _
  let g := A.indicator (1 : I → ℝ)
  have hg : Measurable g := measurable_const.indicator ha
  have hb (x : I) : |g x| ≤ 1 := by simp [g,indicator]; split <;> norm_num
  have hw (i : Fin 4) : Integrable (fun y : Continuum.Q => g (y i)*field τ f y) volume :=
    hi.bdd_mul (hg.comp (measurable_pi_apply i)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb (x i))
  unfold insertion
  rw [integral_finsetSum _ (fun i _ => (slot_int hi i).integrableOn)]
  simp_rw [slot_integral hi ha]
  rw [← integral_finsetSum _ (fun i _ => hw i)]
  convert (h.variations hf hg hb).1 using 1
  apply integral_congr_ae
  filter_upwards with x
  simp only [oneSlot,Fin.sum_univ_four]
  ring

def meanField (f : Event) (p : Continuum.Q) :=
  f.indicator (1 : Triple → ℝ) (p 1,p 2,p 3)

def jointField (f : Event) (p : Continuum.Q) :=
  (both f).indicator (1 : Quad → ℝ) (order4 p)

def clone (τ : ℝ) (f : Event) (x : I) :=
  τ*(∑ i : Fin 3, slot (meanField f) i.succ x) -
    ∑ i : Fin 4, slot (jointField f) i x

lemma slot_mean_zero {f : Event} (hf : MeasurableSet f) (x : I) :
    slot (meanField f) 0 x = M f := by
  have eq : (fun y : Fin 3 → I => meanField f (splitAt 0 (x,y))) =
      fun y => f.indicator 1 (y 0,y 1,y 2) := rfl
  rw [slot,eq,← integral_map Continuum.triple_pres.aemeasurable
    ((show Measurable (f.indicator (1 : Triple → ℝ)) from measurable_const.indicator hf).aestronglyMeasurable),
    Continuum.triple_pres.map_eq, integral_indicator_one hf,M]

lemma slot_field {f : Event} (hf : MeasurableSet f) (τ : ℝ) (i : Fin 4) (x : I) :
    slot (field τ f) i x = τ * slot (meanField f) i x -
      slot (jointField f) i x - (τ*M f - J f) := by
  have e : field τ f = fun y => τ * meanField f y - jointField f y - (τ*M f-J f) := by
    funext y
    by_cases h : (y 1,y 2,y 3) ∈ f <;> simp [field,payoff,meanField,jointField,order4,indicator,mem_prod,h]
  have hs : Measurable (fun y : Fin 3 → I => splitAt i (x,y)) :=
    (splitAt i).measurable.comp (show Measurable (fun y : Fin 3 → I => (x,y)) by fun_prop)
  have int {α : Type} [MeasurableSpace α] {s : Set α} (ha : MeasurableSet s)
      {g : (Fin 3 → I) → α} (hg : Measurable g) :
      Integrable (fun y => s.indicator (1 : α → ℝ) (g y)) volume := by
    apply Integrable.of_bound ((measurable_const.indicator ha).comp hg).aestronglyMeasurable 1
    filter_upwards with y
    change ‖s.indicator (1 : α → ℝ) (g y)‖ ≤ 1
    by_cases h : g y ∈ s
    · rw [indicator_of_mem h]; change ‖(1:ℝ)‖ ≤ 1; norm_num
    · rw [indicator_of_notMem h,norm_zero]; norm_num
  have h₁ : Integrable (fun y => meanField f (splitAt i (x,y))) volume :=
    int hf (g := fun y => (splitAt i (x,y) 1,splitAt i (x,y) 2,splitAt i (x,y) 3)) (by fun_prop)
  have h₂ : Integrable (fun y => jointField f (splitAt i (x,y))) volume :=
    int (both_meas hf) (order4_pres.measurable.comp hs)
  have h₃ : Integrable (fun y => τ * meanField f (splitAt i (x,y)) -
      jointField f (splitAt i (x,y))) volume := (h₁.const_mul τ).sub h₂
  rw [e,slot,integral_sub h₃ (integrable_const _),integral_sub (h₁.const_mul τ) h₂,
    integral_const_mul, integral_const, probReal_univ, one_smul]
  rfl

theorem Best.clone_constant {f : Event} {τ : ℝ} (h : Best τ f) (hf : MeasurableSet f) :
    ∀ᵐ x : I, clone τ f x = 3*τ*M f - 4*J f := by
  filter_upwards [h.insertion_zero hf] with x hx
  simp only [insertion,slot_field hf,Pi.zero_apply,Fin.sum_univ_succ,slot_mean_zero hf,Fin.sum_univ_zero] at hx
  simp only [clone,Fin.sum_univ_succ,Fin.sum_univ_zero]
  linarith

end Colouring.Tree
#print axioms Colouring.Tree.Best.insertion_zero
#print axioms Colouring.Tree.Best.variations
#print axioms Colouring.Tree.Best.clone_constant
