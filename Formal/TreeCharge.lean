module

public import TreeMiddle

@[expose] public section


/-!
C13. By Fubini, each rank y above s whose upper trace is at most x
can be charged against the positive part of the inverse at x. The
first and second intervals of y are disjoint, allowing both estimates
to be used in a single inequality.
-/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

def inverseCost (s : I) (f : Rule) (x : I) :=
  tailWidth f x * max (inverseTrace f x - (s:ℝ)) 0

lemma inverseCost_int {f : Rule} (ha : Alternating f) (s : I) :
    Integrable (inverseCost s f) volume := by
  have hm := (tailWidth_meas ha).mul (((inverse_mono f).measurable.sub
    (measurable_const (a := (s:ℝ)))).max (measurable_const (a := (0:ℝ))))
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards with x
  rw [inverseCost,Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (tailWidth_box _ _).1 (le_max_right _ _))]
  exact (mul_le_of_le_one_left (le_max_right _ _) (tailWidth_box _ _).2).trans
    (max_le ((sub_le_self _ s.2.1).trans measureReal_le_one) zero_le_one)

namespace Charge

def share (f : Rule) (y x : I) :=
  if upperTrace f y ≤ x then tailWidth f x else 0
def payment (f : Rule) (q a y : I) := ∫ x in Ioo q a, share f y x

variable {f : Rule} {s q a : I}

lemma share_nonneg (f : Rule) (x y : I) : 0 ≤ share f y x := by
  unfold share
  split
  · exact (tailWidth_box _ _).1
  · exact le_rfl

lemma payment_nonneg (f : Rule) (q a y : I) : 0 ≤ payment f q a y :=
  integral_nonneg (fun _ => share_nonneg _ _ _)

lemma share_int (ha : Alternating f) (q a : I) :
    Integrable (Function.uncurry (share f)) ((volume : Measure I).prod (volume.restrict (Ioo q a))) := by
  have hm : MeasurableSet {p : I × I | upperTrace f p.1 ≤ p.2} :=
    measurableSet_le ((upperTrace_mono ha).measurable.comp measurable_fst) measurable_snd
  exact ((tailWidth_int ha).integrableOn.comp_snd volume).indicator hm

lemma payment_int (ha : Alternating f) (q a : I) :
    Integrable (payment f q a) volume := (share_int ha q a).integral_prod_left

lemma inverse_cap (ha : Alternating f) {S : Set I} (hS : MeasurableSet S) (hs : S ⊆ Ioi s)
    (x : I) : (∫ y in S, share f y x) ≤ inverseCost s f x := by
  let A := S ∩ {y | upperTrace f y ≤ x}
  have hm : MeasurableSet {y | upperTrace f y ≤ x} :=
    measurableSet_le (upperTrace_mono ha).measurable measurable_const
  have he : (∫ y in S, share f y x) = volume.real A * tailWidth f x := by
    change (∫ y in S, {y | upperTrace f y ≤ x}.indicator (fun _ => tailWidth f x) y) = _
    rw [setIntegral_indicator hm,setIntegral_const,smul_eq_mul]
  have hb : volume.real A ≤ max (inverseTrace f x - (s:ℝ)) 0 := by
    rcases A.eq_empty_or_nonempty with h|⟨y,hy⟩
    · simp [h]
    have h₁ : Iic s ⊆ {z | upperTrace f z ≤ x} :=
      fun z hz => (upperTrace_mono ha (le_trans hz (le_of_lt (hs hy.1)))).trans hy.2
    have h₂ : Disjoint (Iic s) A :=
      disjoint_left.mpr fun z hz h' => (not_lt.mpr (show z ≤ s from hz)) (hs h'.1)
    have h₃ : Iic s ∪ A ⊆ {z | upperTrace f z ≤ x} :=
      union_subset h₁ inter_subset_right
    have hh := measureReal_mono (μ := volume) h₃
    rw [measureReal_union h₂ (hS.inter hm),measureReal_def volume (Iic s),
      unitInterval.volume_Iic,ENNReal.toReal_ofReal s.2.1] at hh
    exact (le_sub_iff_add_le.mpr ((add_comm _ _).trans_le hh)).trans (le_max_left _ _)
  rw [he,inverseCost,mul_comm]
  exact mul_le_mul_of_nonneg_left hb (tailWidth_box f x).1

lemma total (ha : Alternating f) (hs : s ≤ q) :
    (∫ y in Ioo s q, payment f q a y) + (∫ y in Ioo q a, payment f q a y) ≤
      ∫ x in Ioo q a, inverseCost s f x := by
  let S := Ioo s q ∪ Ioo q a
  have ht : MeasurableSet S := measurableSet_Ioo.union measurableSet_Ioo
  have hd : Disjoint (Ioo s q) (Ioo q a) :=
    disjoint_left.mpr fun _ h h' => h.2.not_ge h'.1.le
  have hu : S ⊆ Ioi s := union_subset (fun _ h => h.1) (fun _ h => hs.trans_lt h.1)
  have ih : Integrable (Function.uncurry (share f))
      ((volume.restrict S).prod (volume.restrict (Ioo q a))) := by
    apply (share_int ha q a).mono_measure
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  rw [← setIntegral_union hd measurableSet_Ioo (payment_int ha q a).integrableOn
    (payment_int ha q a).integrableOn]
  unfold payment
  rw [integral_integral_swap ih]
  exact integral_mono ih.integral_prod_right (inverseCost_int ha s).integrableOn
    (inverse_cap ha ht hu)


lemma lower (ha : Alternating f) {y : I} (hy : q ≤ upperTrace f y)
    {G : I → ℝ} (hg : Integrable G volume) {P : ℝ} (hp : 0 ≤ P)
    (h : ∀ᵐ x, x ∈ Ioo q a → G x ≤ tailWidth f x ∧ G x ≤ P) :
    (∫ x in Ioo q a, G x) - P*((upperTrace f y:ℝ)-q) ≤ payment f q a y := by
  let R := Ioo q (upperTrace f y)
  let W := R.indicator (fun _ => P)
  have ih : Integrable (share f y) volume :=
    (tailWidth_int ha).indicator (measurableSet_Ici (a := upperTrace f y))
  have iw : Integrable W volume := (integrable_const P).indicator measurableSet_Ioo
  have he : (∫ x in Ioo q a, W x) ≤ P*((upperTrace f y:ℝ)-q) := by
    have hh : 0 ≤ᵐ[volume] W := Eventually.of_forall fun x => by
      by_cases hx : x ∈ R <;> simp [W,hx,hp]
    apply (setIntegral_le_integral iw hh).trans_eq
    unfold W R
    rw [integral_indicator measurableSet_Ioo,setIntegral_const,massIoo hy,smul_eq_mul,mul_comm]
  have hx : (∫ x in Ioo q a, G x) ≤ ∫ x in Ioo q a, share f y x + W x := by
    refine setIntegral_mono_on_ae hg.integrableOn (ih.add iw).integrableOn measurableSet_Ioo ?_
    filter_upwards [h] with x hx
    intro hm
    rcases le_or_gt (upperTrace f y) x with hs|hs
    · have h' : x ∉ R := fun hh => hh.2.not_ge hs
      simpa [share,hs,W,h'] using (hx hm).1
    have h' : x ∈ R := ⟨hm.1,hs⟩
    simpa [share,not_le.mpr hs,W,h'] using (hx hm).2
  rw [integral_add ih.integrableOn iw.integrableOn] at hx
  unfold payment
  linarith only [hx,he]

lemma total_nonneg (f : Rule) (q a : I) : 0 ≤ ∫ y in Ioo q a, payment f q a y :=
  integral_nonneg (payment_nonneg f q a)

end Charge
end Colouring.Continuum
