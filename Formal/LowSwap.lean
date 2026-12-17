module

public import LowProfile

@[expose] public section


/-! P12. Conditional permutation of a quadruple with one independent
rank. The unused second label lets us reuse the terminal permutation
lemmas unchanged. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.FlatLow
open Terminal

def choose (q s : I) (x : Sample) : Plan :=
  if x.1 < s then
    if x.2.2.2.1 < s then .two
    else if x.2.2.2.2.1 < s then .three
    else if q < x.2.2.2.2.1 ∧ x.2.2.1 < s then .one
    else if x.2.2.2.2.2 < s then .four else .stay
  else .stay

lemma choose_meas (q s : I) : Measurable (choose q s) := by
  unfold choose
  refine Measurable.ite (measurableSet_lt measurable_fst measurable_const) ?_ measurable_const
  refine Measurable.ite (measurableSet_lt (α:=I) (by fun_prop) measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_lt (α:=I) (by fun_prop) measurable_const) measurable_const ?_
  refine Measurable.ite ((measurableSet_lt (α:=I) measurable_const (by fun_prop)).inter
    (measurableSet_lt (α:=I) (by fun_prop) measurable_const)) measurable_const ?_
  exact Measurable.ite (measurableSet_lt (α:=I) (by fun_prop) measurable_const)
    measurable_const measurable_const

theorem chosen (q s : I) : MeasurePreserving (route (choose q s)) volume volume := by
  apply route_mp (choose_meas q s)
  rintro ⟨i,j,a,b,c,d⟩
  let y := (i,j,a,b,c,d)
  suffices ∀ r, choose q s y = r → choose q s (perm r y) = r from this _ rfl
  intro r h
  dsimp only [y,choose] at h
  split_ifs at h <;> subst r
  all_goals simp only [choose,perm,y]; grind

def plug (s i x : I) := if i < s ∧ x < s then i else x
def test (f : Rule) (s i : I) (p : T) := f (plug s i p.1,plug s i p.2.1,plug s i p.2.2)

variable {f : Rule} {s : I}

lemma plug_meas {Ω : Type} [MeasurableSpace Ω] {i x : Ω → I} (s : I)
    (hi : Measurable i) (hx : Measurable x) : Measurable (fun z => plug s (i z) (x z)) :=
  Measurable.ite ((measurableSet_lt (α:=I) hi measurable_const).inter
    (measurableSet_lt (α:=I) hx measurable_const)) hi hx

lemma test_fun {Ω : Type} [MeasurableSpace Ω] {i : Ω → I} {x : Ω → T} (hf : Measurable f)
    (hi : Measurable i) (hx : Measurable x) : Measurable (fun z => test f s (i z) (x z)) :=
  hf.comp ((plug_meas s hi hx.fst).prodMk ((plug_meas s hi hx.snd.fst).prodMk
    (plug_meas s hi hx.snd.snd)))

lemma test_meas (hf : Measurable f) (s i : I) : Measurable (test f s i) :=
  test_fun hf measurable_const measurable_id

lemma plug_mono (s i : I) : Monotone (plug s i) := by
  intro x y he
  unfold plug
  split_ifs <;> grind

lemma test_alt (ha : Alternating f) (s i : I) : Alternating (test f s i) :=
  fun _ _ _ _ _ _ h₁ h₂ h₃ => ha (plug_mono s i h₁) (plug_mono s i h₂) (plug_mono s i h₃)

end Colouring.Continuum.FlatLow
