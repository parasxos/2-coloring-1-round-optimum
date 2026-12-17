module

public import TreeTrial
public import SharpTransfer

@[expose] public section


/-!
Trial against a contact, with no shape assumptions on the contact.
F09 can use any measurable test on the shared pair. On the diffuse strip
the interface selects the upper wedge, which yields the same gain as
integration of the positive part for prices at most the child length.
-/

open MeasureTheory Set
open scoped unitInterval

noncomputable section
namespace Colouring.Tree

theorem asymmetric_event {f : Event} {A : Pairs} (hf : MeasurableSet f)
    (ha : MeasurableSet A) {u b τ D : ℝ}
    (hu : 0 < u) (hu' : u < 1/2) (hb : b*τ = u)
    (hb' : 0 < b) (hb'' : b < 1/2) (hd : 0 ≤ D) (hd' : D ≤ u) :
    ∃ g : Event, MeasurableSet g ∧
      1-2*M g+2*J g = Sharp.asymmetric u b (M f) (J f) (excess τ f A) D := by
  let s : I := ⟨1-((1-u)/2+D/2), by constructor <;> linarith⟩
  let y : I := ⟨1-((1-u)/2-D/2), by constructor <;> linarith⟩
  let a : I := ⟨b,hb'.le,by linarith⟩
  have he : (s:ℝ) = 1-((1-u)/2+D/2) := rfl
  have hy : (y:ℝ) = 1-((1-u)/2-D/2) := rfl
  have hab : (a:ℝ) = b := rfl
  have hp : (0:I) < a := hb'
  have has : a ≤ s := (show (a:ℝ) ≤ s by linarith)
  have hsy : s ≤ y := (show (s:ℝ) ≤ y by linarith)
  obtain ⟨mg,hg,hm,hj⟩ := embed_moments hp has hf
  let T : Trial := ⟨s,y,hsy,embed hp s f,extendPairs hp s A,mg,pair_meas hp s ha,
    hg,pair_sub hp has A⟩
  have hx := excess_extend hp has hf ha τ u hb
  refine ⟨T.rule,T.measurable_rule,?_⟩
  rw [show 1-2*M T.rule+2*J T.rule = 1-2*(M T.rule-J T.rule) by ring, T.count]
  simp only [show T.s = s from rfl, show T.y = y from rfl, show T.G = embed hp s f from rfl,
    show T.A = extendPairs hp s A from rfl, hm, hj,
    show 1 - (1-(s:ℝ)) - (1-(y:ℝ)) = u by linarith, hx, hab]
  rw [he, hy, Sharp.asymmetric]
  ring

def incoming (f : Event) (p : I × I) : ℝ := volume.real {x : I | (x,p) ∈ f}
def outgoing (f : Event) (p : I × I) : ℝ := volume.real {x : I | (p.1,p.2,x) ∈ f}
def hingeIn (τ : ℝ) (f : Event) := ∫ p, max (incoming f p - τ) 0
def hingeOut (τ : ℝ) (f : Event) := ∫ p, max (outgoing f p - τ) 0

lemma incoming_meas {f : Event} (hf : MeasurableSet f) : Measurable (incoming f) :=
  (measurable_measure_prodMk_right (μ := volume) hf).ennreal_toReal

lemma selected_mass {f : Event} {A : Pairs} (hf : MeasurableSet f) (ha : MeasurableSet A) :
    M (selected f A) = ∫ p, A.indicator (incoming f) p := by
  have hm := selected_meas hf ha
  erw [M, ← integral_indicator_one hm, Measure.volume_eq_prod,
    integral_prod_symm _ ((integrable_const 1).indicator hm)]
  apply integral_congr_ae
  filter_upwards with p
  by_cases hp : p ∈ A
  · rw [indicator_of_mem hp, incoming, ← integral_indicator_one
      (show MeasurableSet {x : I | (x,p) ∈ f} from
        hf.preimage (show Measurable (fun x : I => (x,p)) by fun_prop))]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : (x,p) ∈ f <;> simp [selected, indicator, hp, h]
  · simp [selected, indicator, hp]

lemma hinge_test {f : Event} (hf : MeasurableSet f) (τ : ℝ) :
    ∃ A : Pairs, MeasurableSet A ∧ excess τ f A = hingeIn τ f := by
  let A := {p | τ < incoming f p}
  have ha : MeasurableSet A := measurableSet_lt measurable_const (incoming_meas hf)
  have hi : Integrable (incoming f) volume := by
    refine Integrable.of_bound (incoming_meas hf).aestronglyMeasurable 1 ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, incoming, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hi' : Integrable (fun x => τ*A.indicator (1 : I × I → ℝ) x) volume :=
    ((integrable_const 1).indicator ha).const_mul τ
  refine ⟨A,ha,?_⟩
  rw [excess, selected_mass hf ha, ← integral_indicator_one ha, ← integral_const_mul,
    ← integral_sub (hi.indicator ha) hi', hingeIn]
  apply integral_congr_ae
  filter_upwards with p
  by_cases h : τ < incoming f p
  · simp [indicator, A, h, max_eq_left (sub_nonneg.mpr h.le)]
  · simp [indicator, A, h, max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]

def rev₃ (x : Triple) : Triple := (x.2.2,x.2.1,x.1)
def rev₄ (x : Quad) : Quad := (x.2.2.2,x.2.2.1,x.2.1,x.1)
def reverse (f : Event) : Event := rev₃ ⁻¹' f

lemma rev₃_pres : MeasurePreserving rev₃ volume volume := by
  have a : MeasurePreserving (fun x : Triple => ((x.1,x.2.1),x.2.2)) volume volume :=
    MeasurePreserving.symm MeasurableEquiv.prodAssoc volume_preserving_prodAssoc
  have b : MeasurePreserving (Prod.swap : (I × I) × I → Triple) volume volume :=
    Measure.measurePreserving_swap
  have c : MeasurePreserving (Prod.swap : I × I → I × I) volume volume :=
    Measure.measurePreserving_swap
  exact ((MeasurePreserving.id (volume : Measure I)).prod c).comp (b.comp a)

lemma rev₄_pres : MeasurePreserving rev₄ volume volume :=
  ((MeasurePreserving.id (volume : Measure I)).prod rev₃_pres).comp rot_pres

lemma reverse_moments {f : Event} (hf : MeasurableSet f) :
    MeasurableSet (reverse f) ∧ M (reverse f) = M f ∧ J (reverse f) = J f := by
  refine ⟨hf.preimage rev₃_pres.measurable,
    rev₃_pres.measureReal_preimage hf.nullMeasurableSet,?_⟩
  have h : both (reverse f) = rev₄ ⁻¹' both f := by
    ext x
    exact and_comm
  rw [J,h,J]
  exact rev₄_pres.measureReal_preimage (both_meas hf).nullMeasurableSet

lemma reverse_hinge (f : Event) (τ : ℝ) : hingeIn τ (reverse f) = hingeOut τ f :=
  integral_prod_swap (μ := (volume : Measure I)) (ν := (volume : Measure I))
    (fun p => max (outgoing f p - τ) 0)

def hinge (τ : ℝ) (f : Event) := max (hingeIn τ f) (hingeOut τ f)

theorem oriented_test {f : Event} (hf : MeasurableSet f) (τ : ℝ) :
    ∃ (g : Event) (A : Pairs), MeasurableSet g ∧ MeasurableSet A ∧
      M g = M f ∧ J g = J f ∧ excess τ g A = hinge τ f := by
  rcases le_total (hingeOut τ f) (hingeIn τ f) with h|h
  · obtain ⟨A,ha,he⟩ := hinge_test hf τ
    exact ⟨f,A,hf,ha,rfl,rfl,he.trans (max_eq_left h).symm⟩
  · obtain ⟨hg,hm,hj⟩ := reverse_moments hf
    obtain ⟨A,ha,he⟩ := hinge_test hg τ
    exact ⟨reverse f,A,hg,ha,hm,hj,he.trans ((reverse_hinge _ _).trans (max_eq_right h).symm)⟩

end Colouring.Tree
