module

public import Moments
public import SharpPrefix
public import TreeScale
public import Target

@[expose] public section


open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open Colouring.Tree

def gainAt (τ : ℝ) (s : Tree.Event) := τ*(M s-1/3)-J s

def Opt (τ v : ℝ) : Prop :=
  (∃ s : Tree.Event, MeasurableSet s ∧ gainAt τ s = v) ∧
  ∀ s : Tree.Event, MeasurableSet s → gainAt τ s ≤ v

lemma exists_opt (τ : ℝ) : ∃ v, Opt τ v := by
  obtain ⟨f,hf,_,h⟩ := price_selection τ
  refine ⟨_,⟨event f,event_meas hf,rfl⟩,fun s hs => ?_⟩
  unfold gainAt
  linarith only [h s hs]

def gainMax (τ : ℝ) := (exists_opt τ).choose

lemma opt (τ : ℝ) : Opt τ (gainMax τ) := (exists_opt τ).choose_spec

lemma scaled_trial (τ : ℝ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) {s : Tree.Event}
    (hs : MeasurableSet s) : ∃ t : Tree.Event, MeasurableSet t ∧
      gainAt (a*τ) t = a^4 * gainAt τ s := by
  let b : I := ⟨a,ha.le,ha'⟩
  obtain ⟨t,ht,_,hm,hj⟩ := extension (show (0:I) < b from ha) (show b ≤ 1 from ha') hs
  refine ⟨t,ht,?_⟩
  unfold gainAt
  rw [hm,hj]
  simp only [b,show ((1:I):ℝ) = 1 from rfl]
  ring

lemma monotone_scale (τ : ℝ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    a^4 * gainMax τ ≤ gainMax (a*τ) := by
  obtain ⟨s,hs,he⟩ := (opt τ).1
  obtain ⟨t,ht,ht'⟩ := scaled_trial τ ha ha' hs
  rw [← he, ← ht']
  exact (opt _).2 t ht

lemma mass_outside {X : Type} [MeasureSpace X] [IsFiniteMeasure (volume : Measure X)]
    {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (∫ x in tᶜ, s.indicator (1 : X → ℝ) x) = volume.real s - volume.real (s ∩ t) := by
  rw [integral_indicator_one hs,measureReal_def,Measure.restrict_apply hs,
    show s ∩ tᶜ = s \ (s ∩ t) by ext; simp]
  exact measureReal_sdiff inter_subset_left (hs.inter ht)

lemma remove_prefix {f : Rule} (hf : Measurable f) (ha : Alternating f)
    {b : I} (hb : b < 1) {τ : ℝ} (ht : 0 < τ) (hk : 9/8 * τ ≤ 1-(b:ℝ)) :
    gainAt τ (event f) ≤ gainAt τ (event f ∩ Sharp.highTriple b) +
      τ * (1-(1-(b:ℝ))^3)/3 := by
  let s := event f
  let g : Sharp.Rule := s.indicator 1
  have hs : MeasurableSet s := event_meas hf
  have hg : Measurable g := measurable_const.indicator hs
  have hr (p) : g p ∈ Icc (0:ℝ) 1 := by simp [g,indicator]; split <;> norm_num
  have hc : Sharp.Compressed g := by
    intro a b c x y z h1 h2 h3
    have h := Bool.le_iff_imp.mp (ha h1 h2 h3)
    simp only [g,s,event,indicator,mem_ofPred_eq,Pi.one_apply]
    split_ifs <;> try norm_num
    all_goals grind
  have he : Sharp.pair g = (both s).indicator 1 := by
    funext p
    change s.indicator (1 : Tree.Triple → ℝ) (left p) * s.indicator 1 p.2 =
      (both s).indicator 1 p
    by_cases h₁ : left p ∈ s <;> by_cases h₂ : p.2 ∈ s
    · rw [indicator_of_mem h₁, indicator_of_mem h₂, indicator_of_mem (show p ∈ both s from ⟨h₁,h₂⟩)]
      simp
    · rw [indicator_of_notMem h₂, mul_zero,
        indicator_of_notMem (show p ∉ both s from fun h => h₂ h.2)]
    all_goals rw [indicator_of_notMem h₁, zero_mul,
        indicator_of_notMem (show p ∉ both s from fun h => h₁ h.1)]
  have h := Sharp.prefix_bound hg hr hc hb (β := 1/τ)
    (by rw [one_div, inv_mul_eq_div,le_div_iff₀ ht]; exact hk)
  have ht3 : MeasurableSet (Sharp.highTriple b) :=
    measurableSet_Ioi.prod (measurableSet_Ioi.prod measurableSet_Ioi)
  have ht4 : MeasurableSet (Sharp.highQuad b) := measurableSet_Ioi.prod ht3
  have he' : both s ∩ Sharp.highQuad b = both (s ∩ Sharp.highTriple b) := by
    ext x; simp only [both,Sharp.highQuad,Sharp.highTriple,left,mem_inter_iff,mem_preimage,mem_prod]
    tauto
  rw [he, mass_outside (both_meas hs) ht4, he'] at h
  unfold g at h
  rw [mass_outside hs ht3,one_div,inv_mul_eq_div,le_div_iff₀ ht] at h
  unfold gainAt M J
  unfold s at h
  linarith only [h]

lemma prefix_upper {τ : ℝ} (ht : 0 < τ) (hu : τ ≤ 8/9) :
    gainMax τ ≤ (9/8*τ)^4 * gainMax (8/9) := by
  let a := 9/8*τ
  let b : I := ⟨1-a,by constructor <;> unfold a <;> linarith⟩
  have hb : b < 1 := show 1 - a < 1 by unfold a; linarith
  have he : 1 - (b:ℝ) = a := sub_sub_cancel 1 a
  obtain ⟨f,hf,ha,hmax⟩ := price_selection τ
  have h₁ : gainMax τ ≤ gainAt τ (event f) := by
    obtain ⟨s,hs,hh⟩ := (opt τ).1
    rw [← hh]
    unfold gainAt
    linarith only [hmax s hs]
  have h₂ := remove_prefix hf ha hb ht he.ge
  let s := event f ∩ Sharp.highTriple b
  have hs : MeasurableSet s := (event_meas hf).inter
    (measurableSet_Ioi.prod (measurableSet_Ioi.prod measurableSet_Ioi))
  have sub : s ⊆ Ioc b 1 ×ˢ Ioc b 1 ×ˢ Ioc b 1 :=
    fun p h => ⟨⟨h.2.1,p.1.2.2⟩,⟨h.2.2.1,p.2.1.2.2⟩,⟨h.2.2.2,p.2.2.2.2⟩⟩
  obtain ⟨t,ht',hm,hj⟩ := unscale hb hs sub
  apply (h₁.trans h₂).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left ((opt (8/9)).2 t ht') (pow_nonneg (by positivity) 4))
  change gainAt τ s + _ ≤ _
  unfold gainAt
  rw [hm,hj,he]
  unfold a
  exact le_of_eq (by ring)

def gamma := gainMax (8/9) / (8*(8/9)^4)

theorem quartic {τ : ℝ} (ht : 0 < τ) (hu : τ ≤ 8/9) :
    gainMax τ = 8*gamma*τ^4 := by
  have h := monotone_scale (8/9) (a := 9/8*τ) (by linarith) (by linarith)
  rw [show 9/8*τ*(8/9) = τ by ring] at h
  rw [le_antisymm (prefix_upper ht hu) h]
  unfold gamma
  ring

theorem supporting {τ : ℝ} (ht : 0 < τ) : gainMax τ ≤ 8*gamma*τ^4 := by
  rcases le_total τ (8/9) with hu|hu
  · exact (quartic ht hu).le
  have h := monotone_scale τ (a := 8/9/τ) (by positivity)
    (by rw [div_le_iff₀ ht]; linarith)
  rw [div_mul_cancel₀ _ ht.ne',quartic (by norm_num) le_rfl,div_pow,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity : 0 < τ^4)] at h
  linarith only [h]

theorem universal_support {s : Tree.Event} (hs : MeasurableSet s) (τ : ℝ) (ht : 0 < τ) :
    τ*(M s-1/3)-J s ≤ 8*gamma*τ^4 := ((opt τ).2 s hs).trans (supporting ht)

theorem gamma_lower : gammaT ≤ gamma := by
  let z : Stage := {
    r := r, i := 1/4, L := 1, hr := by linarith [r_bounds.1]
    hr' := by linarith [r_bounds.2], hi := by norm_num
    fit := by change _ ≤ (1:ℝ); nlinarith [r_bounds.2] }
  have hc : J z.rule - 2*(1/4)*M z.rule = -2/3*(1/4)*(1:ℝ)^3 + coeff r/2*(1/4)^4 := z.cost
  linarith only [hc,coeff_eq,universal_support z.rule_meas (1/2) (by norm_num)]

end Colouring.Continuum
#print axioms Colouring.Continuum.quartic
#print axioms Colouring.Continuum.supporting
#print axioms Colouring.Continuum.gamma_lower
