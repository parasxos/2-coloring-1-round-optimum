module

public import TreeInsertion

@[expose] public section


/-!
M04. Insert an arbitrary new type, or law of types, without assuming
absolute continuity. Its decisions in any two windows use the same label.
The new law can be a point mass on an unused element of the label space.
-/
open MeasureTheory Set Filter
open scoped unitInterval NNReal ENNReal Topology

noncomputable section
namespace Colouring.Tree.Novel
variable {X : Type} [MeasurableSpace X]

abbrev Window (X : Type) := X × X × X
abbrev Four (X : Type) := X × X × X × X
def joint (G : Set (Window X)) : Set (Four X) :=
  {p | (p.1,p.2.1,p.2.2.1) ∈ G ∧ p.2 ∈ G}
def mean (G : Set (Window X)) (a b c : Measure X) := (a.prod (b.prod c)).real G
def adjacent (G : Set (Window X)) (a b c d : Measure X) :=
  (a.prod (b.prod (c.prod d))).real (joint G)

def term (G : Set (Window X)) (τ V : ℝ) (a b c d : Measure X) : ℝ :=
  let m := a.prod (b.prod (c.prod d))
  τ*m.real (univ ×ˢ G) - m.real (joint G) - V*m.real univ

private lemma plus_real {α : Type} [MeasurableSpace α] (a b : Measure α)
    [IsFiniteMeasure a] [IsFiniteMeasure b] (S : Set α) :
    (a+b).real S = a.real S + b.real S := measureReal_add_apply

private lemma scale_real {α : Type} [MeasurableSpace α] (a : Measure α)
    (t : ℝ≥0) (S : Set α) : (t • a).real S = t * a.real S := by
  simp [measureReal_def,Measure.smul_apply,ENNReal.toReal_mul]

variable (G : Set (Window X)) (τ V : ℝ)
variable (μ ν a b c : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  [IsFiniteMeasure a] [IsFiniteMeasure b] [IsFiniteMeasure c]

private lemma mix₁ (t : ℝ≥0) :
    term G τ V (μ+t • ν) a b c = term G τ V μ a b c + t * term G τ V ν a b c := by
  simp only [term,Measure.add_prod,Measure.prod_smul_left,plus_real,scale_real]
  ring

private lemma mix₂ (t : ℝ≥0) :
    term G τ V a (μ+t • ν) b c = term G τ V a μ b c + t * term G τ V a ν b c := by
  simp only [term,Measure.add_prod,Measure.prod_add,Measure.prod_smul_left,Measure.prod_smul_right,
    plus_real,scale_real]
  ring

private lemma mix₃ (t : ℝ≥0) :
    term G τ V a b (μ+t • ν) c = term G τ V a b μ c + t * term G τ V a b ν c := by
  simp only [term,Measure.add_prod,Measure.prod_add,Measure.prod_smul_left,Measure.prod_smul_right,
    plus_real,scale_real]
  ring

private lemma mix₄ (t : ℝ≥0) :
    term G τ V a b c (μ+t • ν) = term G τ V a b c μ + t * term G τ V a b c ν := by
  simp only [term,Measure.prod_add,Measure.prod_smul_right,plus_real,scale_real]
  ring

def firstOrder := term G τ V ν μ μ μ + term G τ V μ ν μ μ +
      term G τ V μ μ ν μ + term G τ V μ μ μ ν

theorem upper (h₀ : term G τ V μ μ μ μ = 0)
    (h : ∀ ρ : Measure X, IsFiniteMeasure ρ → term G τ V ρ ρ ρ ρ ≤ 0) :
    firstOrder G τ V μ ν ≤ 0 := by
  let B := term G τ V ν ν μ μ + term G τ V ν μ ν μ + term G τ V ν μ μ ν +
      term G τ V μ ν ν μ + term G τ V μ ν μ ν + term G τ V μ μ ν ν
  let C := term G τ V μ ν ν ν + term G τ V ν μ ν ν + term G τ V ν ν μ ν + term G τ V ν ν ν μ
  let D := term G τ V ν ν ν ν
  have ht : Continuous (fun t : ℝ => firstOrder G τ V μ ν + t*B+t^2*C+t^3*D) := by fun_prop
  have hl : Tendsto (fun t : ℝ => firstOrder G τ V μ ν + t*B+t^2*C+t^3*D)
      (𝓝[>] 0) (𝓝 (firstOrder G τ V μ ν)) := by
    simpa using (ht.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply le_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with t hp
  have hp' : 0 < t := hp
  let e : ℝ≥0 := ⟨t,hp'.le⟩
  have hu := h (μ+e • ν) inferInstance
  simp only [mix₁,mix₂,mix₃,mix₄,h₀,show (e:ℝ)=t from rfl] at hu
  apply nonpos_of_mul_nonpos_right _ hp'
  unfold firstOrder B C D
  linarith only [hu]

section New
variable {G : Set (Window X)} {τ : ℝ} {f : Event}

lemma term_prob (V : ℝ) (a b c d : Measure X) [IsProbabilityMeasure a]
    [IsProbabilityMeasure b] [IsProbabilityMeasure c] [IsProbabilityMeasure d] :
    term G τ V a b c d = τ*mean G b c d-adjacent G a b c d - V := by
  dsimp only [term]
  rw [measureReal_prod_prod,probReal_univ,probReal_univ,one_mul,mul_one]
  rfl

variable [StandardBorelSpace X]
lemma reweighted (h : Best τ f) (hg : MeasurableSet G) (ρ : Measure X)
    [IsProbabilityMeasure ρ] :
    term G τ (τ*M f-J f) ρ ρ ρ ρ ≤ 0 := by
  obtain ⟨e,he⟩ := Continuum.iid_decoder ρ
  have ht := he.prod (he.prod he)
  have hq := he.prod ht
  let g := Prod.map e (Prod.map e e) ⁻¹' G
  have hm : M g = mean G ρ ρ ρ := ht.measureReal_preimage hg.nullMeasurableSet
  have hj : MeasurableSet (joint G) :=
    (hg.preimage (show Measurable (fun x : Four X => (x.1,x.2.1,x.2.2.1)) by fun_prop)).inter
      (hg.preimage measurable_snd)
  have heq : J g = adjacent G ρ ρ ρ ρ := hq.measureReal_preimage hj.nullMeasurableSet
  rw [term_prob,← hm,← heq]
  exact sub_nonpos.mpr (h g (hg.preimage ht.measurable))

lemma reweighted_finite (h : Best τ f) (hg : MeasurableSet G) (ρ : Measure X)
    [IsFiniteMeasure ρ] :
    term G τ (τ*M f-J f) ρ ρ ρ ρ ≤ 0 := by
  by_cases hz : ρ univ = 0
  · have hρ : ρ = 0 := Measure.measure_univ_eq_zero.mp hz
    simp [hρ,term,measureReal_def]
  let d : ℝ≥0 := ((ρ univ)⁻¹).toNNReal
  have hd : (d:ℝ≥0∞) = (ρ univ)⁻¹ := ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hz)
  have hp : (0:ℝ) < d :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top ρ _)) (ENNReal.inv_ne_top.mpr hz)
  have : IsProbabilityMeasure (d • ρ) := ⟨by
    rw [Measure.smul_apply]
    change (d:ℝ≥0∞)*ρ univ = 1
    rw [hd, ENNReal.inv_mul_cancel hz (measure_ne_top ρ _)]⟩
  have he := reweighted h hg (d • ρ)
  have heq : term G τ (τ*M f-J f) (d • ρ) (d • ρ) (d • ρ) (d • ρ) =
      (d:ℝ)^4*term G τ (τ*M f-J f) ρ ρ ρ ρ := by
    simp only [term,Measure.prod_smul_left,Measure.prod_smul_right,scale_real]
    ring
  rw [heq] at he
  exact nonpos_of_mul_nonpos_right he (pow_pos hp 4)

/-- M04 for a competing law ν. The reference law μ can give a new label
zero mass. Measurability and agreement with the old optimum in score are
the only assumptions on the extended decoder. -/
theorem insertion_bound (h : Best τ f) (hg : MeasurableSet G)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (he : τ*mean G μ μ μ-adjacent G μ μ μ μ = τ*M f-J f) :
    τ*(mean G ν μ μ + mean G μ ν μ + mean G μ μ ν) -
      (adjacent G ν μ μ μ + adjacent G μ ν μ μ + adjacent G μ μ ν μ + adjacent G μ μ μ ν)
      ≤ 3*τ*M f - 4*J f + τ*(M f-mean G μ μ μ) := by
  have h₀ : term G τ (τ*M f-J f) μ μ μ μ = 0 := by rw [term_prob,he,sub_self]
  have hi := upper G τ (τ*M f-J f) μ ν h₀ (fun ρ _ => reweighted_finite h hg ρ)
  simp only [firstOrder,term_prob] at hi
  linarith only [hi]

theorem new_type (h : Best τ f) (hg : MeasurableSet G)
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X)
    (hm : mean G μ μ μ = M f) (hj : adjacent G μ μ μ μ = J f) :
    let ν := Measure.dirac x
    τ*(mean G ν μ μ + mean G μ ν μ + mean G μ μ ν) -
      (adjacent G ν μ μ μ + adjacent G μ ν μ μ + adjacent G μ μ ν μ + adjacent G μ μ μ ν)
      ≤ 3*τ*M f - 4*J f := by
  simpa only [hm,sub_self,mul_zero,add_zero] using
    (insertion_bound h hg μ (Measure.dirac x) (by rw [hm,hj]))

end New
end Colouring.Tree.Novel
#print axioms Colouring.Tree.Novel.new_type
