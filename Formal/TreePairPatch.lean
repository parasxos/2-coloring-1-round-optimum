module

public import TreePairFields

@[expose] public section


/-!
M06. Replace both sections when an ordered pair belongs to a test set.
A shared occurrence contributes its exact interaction. The only other
interaction involves two disjoint pairs, whose law factors.
-/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.PairStep

open Classical in
def patch (S : Set P) (f u v : Rule) (x : T) : Bool :=
  if x.2 ∈ S then u x else if (x.1,x.2.1) ∈ S then v x else f x

variable {f u v : Rule} {S : Set P}

lemma patch_meas (hs : MeasurableSet S) (hf : Measurable f) (hu : Measurable u) (hv : Measurable v) :
    Measurable (patch S f u v) :=
  Measurable.ite (hs.preimage measurable_snd) hu
    (Measurable.ite (hs.preimage (measurable_fst.prodMk measurable_snd.fst)) hv hf)

lemma patch_linear (t : ℝ) (hs : Separate S) :
    linear t f (patch S f u v) =
      fun x => gate inward S (linear t f u) x + gate outward S (linear t f v) x := by
  classical
  funext x
  have he : (inward.symm x).1 = x.2 := rfl
  have he' : (outward.symm x).1 = (x.1,x.2.1) := rfl
  have hi := hs x.1 x.2.1 x.2.2
  by_cases hx : (x.1,x.2.1) ∈ S
  · simp only [gate,indicator,mem_ofPred_eq,he,he',ite_eq_left hx,ite_eq_right (hi hx),
      linear,diff,patch,zero_add]
  by_cases hy : x.2 ∈ S
  · simp only [gate,indicator,mem_ofPred_eq,he,he',ite_eq_right hx,ite_eq_left hy,
      linear,diff,patch,add_zero]
  simp only [gate,indicator,mem_ofPred_eq,he,he',ite_eq_right hx,ite_eq_right hy,
    linear,diff,patch,sub_self,mul_zero,add_zero]

def middle (x : Q) : P × P := ((x 1,x 2),(x 0,x 3))
def edges (x : Q) : P × P := ((x 0,x 1),(x 2,x 3))

lemma edges_mp : MeasurePreserving edges volume volume :=
  (MeasurePreserving.symm MeasurableEquiv.prodAssoc volume_preserving_prodAssoc).comp Tree.order4_pres

lemma middle_mp : MeasurePreserving middle volume volume := by
  have hm : MeasurePreserving (fun x : Tree.Quad => ((x.1,x.2.1),x.2.2)) volume volume :=
    MeasurePreserving.symm MeasurableEquiv.prodAssoc volume_preserving_prodAssoc
  have hr := Tree.rot_pres.comp (Tree.rot_pres.comp (Tree.rot_pres.comp Tree.order4_pres))
  have hs : MeasurePreserving (fun p : P × P => (p.1,p.2.swap)) volume volume :=
    (MeasurePreserving.id volume).prod Measure.measurePreserving_swap
  exact hs.comp (hm.comp hr)

lemma patch_interaction (hs : Separate S) (x : Q) :
    interaction f (patch S f u v) x ≤
      (S ×ˢ (univ : Set P)).indicator (shared f u v) (middle x) +
      (S ×ˢ S).indicator (1 : P × P → ℝ) (edges x) := by
  classical
  by_cases h : (x 1,x 2) ∈ S
  · have hn := hs _ _ (x 3) h
    have hl : (x 0,x 1) ∉ S := fun e => hs _ _ _ e h
    simp [interaction,diff,patch,middle,edges,shared,indicator,h,hn,hl]
  rw [indicator_of_notMem (show middle x ∉ S ×ˢ (univ : Set P) from fun e => h e.1),zero_add]
  by_cases hl : (x 0,x 1) ∈ S
  · by_cases hr : (x 2,x 3) ∈ S
    · rw [indicator_of_mem (show edges x ∈ S ×ˢ S from ⟨hl,hr⟩),Pi.one_apply]
      have h' : ‖interaction f (patch S f u v) x‖ ≤ 1 := by
        rw [interaction,norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (norm_diff _ _ _)).trans (norm_diff _ _ _)
      exact (le_abs_self _).trans h'
    simp [interaction,diff,patch,edges,indicator,h,hl,hr]
  simp [interaction,diff,patch,edges,indicator,h,hl]

lemma patch_bound_of_comparison (t : ℝ) (hf : Measurable f) (hu : Measurable u) (hv : Measurable v)
    (ho : tilt t (point f) ≤ tilt t (point (patch S f u v))) (hs : MeasurableSet S) (hi : Separate S) :
    (∫ p in S, gain t f u v p) ≤ (volume.real S)^2 := by
  let g := patch S f u v
  have hg : Measurable g := patch_meas hs hf hu hv
  let H := (S ×ˢ (univ : Set P)).indicator (shared f u v)
  let E := (S ×ˢ S).indicator (1 : P × P → ℝ)
  have ih : Integrable H volume := (shared_full_int hf hu hv).indicator (hs.prod MeasurableSet.univ)
  have ie : Integrable E volume := (integrable_const 1).indicator (hs.prod hs)
  have hiH : Integrable (fun x => H (middle x)) volume :=
    middle_mp.integrable_comp_of_integrable ih
  have hiE : Integrable (fun x => E (edges x)) volume :=
    edges_mp.integrable_comp_of_integrable ie
  have heH : (∫ x, H (middle x)) =
      ∫ p in S, row inward (diff f u) p * row outward (diff f v) p := by
    have hm : Measurable H := (shared_meas hf hu hv).indicator (hs.prod MeasurableSet.univ)
    rw [← integral_map middle_mp.aemeasurable hm.aestronglyMeasurable,middle_mp.map_eq]
    exact shared_eq hf hu hv hs
  have heE : (∫ x, E (edges x)) = (volume.real S)^2 := by
    have hm : Measurable E := measurable_const.indicator (hs.prod hs)
    rw [← integral_map edges_mp.aemeasurable hm.aestronglyMeasurable,edges_mp.map_eq]
    unfold E
    rw [integral_indicator_one (hs.prod hs),Tree.vprod,sq]
  have hb : (∫ x, interaction f g x) ≤ (∫ x, H (middle x)+E (edges x)) :=
    integral_mono (integrable_interaction hf hg) (hiH.add hiE) (patch_interaction hi)
  rw [integral_add hiH hiE,heH,heE] at hb
  obtain ⟨_,hx⟩ := variation t hf hg
  have hv' : tilt t (point f) ≤ tilt t (point g) := ho
  have iu := (variation t hf hu).1
  have iv := (variation t hf hv).1
  have heL : linear t f g = fun x =>
      gate inward S (linear t f u) x + gate outward S (linear t f v) x := patch_linear t hi
  rw [heL, integral_add (gate_int inward hs iu) (gate_int outward hs iv),
    gate_eq inward_mp hs iu,gate_eq outward_mp hs iv] at hx
  unfold gain
  erw [integral_sub ((row_int inward_mp iu).add (row_int outward_mp iv)).integrableOn
    (shared_int hf hu hv).integrableOn,
    integral_add (row_int inward_mp iu).integrableOn (row_int outward_mp iv).integrableOn]
  linarith only [hv',hx,hb]

lemma patch_bound (t : ℝ) (hf : Measurable f) (hu : Measurable u) (hv : Measurable v)
    (ho : Optimal t f) (hs : MeasurableSet S) (hi : Separate S) :
    (∫ p in S, gain t f u v p) ≤ (volume.real S)^2 :=
  patch_bound_of_comparison t hf hu hv (ho _ (patch_meas hs hf hu hv)) hs hi

theorem ordered_gain {t : ℝ} (hf : Measurable f) (hu : Measurable u) (hv : Measurable v)
    (ho : Optimal t f) : ∀ᵐ p, gain t f u v p ≤ 0 :=
  ae_nonpos (gain_meas t hf hu hv) (gain_int t hf hu hv)
    (fun _ hs hi => patch_bound t hf hu hv ho hs hi)

end Colouring.Continuum.PairStep
#print axioms Colouring.Continuum.PairStep.ordered_gain
