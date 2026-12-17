module

public import Colouring

@[expose] public section

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

abbrev Rule := I × I × I → Bool
abbrev Q := Fin 4 → I
def mass (f : I → Bool) : I :=
  ⟨volume.real {x | f x = true}, measureReal_nonneg, measureReal_le_one⟩
def hi (f : I → Bool) (x : I) := if σ (mass f) < x then true else false
def lo (f : I → Bool) (x : I) := if x < mass f then true else false

lemma mass_mono {f g : I → Bool} (h : f ≤ g) : mass f ≤ mass g := by
  refine measureReal_mono ?_
  intro x hx
  exact top_unique ((show true = f x from Eq.symm hx).le.trans (h x))

lemma hi_mono {f g : I → Bool} {x y : I} (h : f ≤ g) (hxy : x ≤ y) : hi f x ≤ hi g y := by
  by_cases a : σ (mass f) < x
  · have b := lt_of_le_of_lt (unitInterval.symm_le_symm.mpr (mass_mono h)) (a.trans_le hxy)
    simp [hi,b]
  · simp [hi,a]

lemma lo_mono {f g : I → Bool} {x y : I} (h : f ≤ g) (hxy : y ≤ x) : lo f x ≤ lo g y := by
  by_cases a : x < mass f
  · have b := (hxy.trans_lt a).trans_le (mass_mono h)
    simp [lo,b]
  · simp [lo,a]

lemma mass_meas {X : Type} [MeasurableSpace X] {f : X → I → Bool}
    (h : Measurable fun p : X × I => f p.1 p.2) : Measurable fun x => mass (f x) :=
  ((measurable_measure_prodMk_left (ν := volume)
    (measurableSet_eq_fun h (measurable_const (a := true)))).ennreal_toReal).subtype_mk

lemma hi_meas {X : Type} [MeasurableSpace X] {f : X → I → Bool} {g : X → I}
    (h : Measurable fun p : X × I => f p.1 p.2) (hg : Measurable g) :
    Measurable fun x => hi (f x) (g x) :=
  Measurable.ite (measurableSet_lt
    (unitInterval.continuous_symm.measurable.comp (mass_meas h)) hg) measurable_const measurable_const

lemma lo_meas {X : Type} [MeasurableSpace X] {f : X → I → Bool} {g : X → I}
    (h : Measurable fun p : X × I => f p.1 p.2) (hg : Measurable g) :
    Measurable fun x => lo (f x) (g x) :=
  Measurable.ite (measurableSet_lt hg (mass_meas h)) measurable_const measurable_const

def fiber (f : I → Bool) (c : Bool) := {x | f x = c}

lemma fiber_hi (f : I → Bool) (hf : Measurable f) (c : Bool) :
    volume (fiber (hi f) c) = volume (fiber f c) := by
  cases c
  · have he : fiber f false = (fiber f true)ᶜ := by ext x; simp [fiber]
    rw [he, measure_compl (show MeasurableSet (fiber f true) from measurableSet_eq_fun hf measurable_const) (measure_ne_top _ _)]
    rw [show fiber (hi f) false = Iic (σ (mass f)) by ext; simp [fiber,hi],
      unitInterval.volume_Iic, unitInterval.coe_symm_eq, ENNReal.ofReal_sub 1
        (mass f).2.1, ENNReal.ofReal_one, measure_univ]
    simp [mass, measureReal_def, fiber]
  · rw [show fiber (hi f) true = Ioi (σ (mass f)) by ext; simp [fiber,hi],
      unitInterval.volume_Ioi, unitInterval.coe_symm_eq, sub_sub_cancel]
    simp [mass, measureReal_def, fiber]

lemma fiber_lo (f : I → Bool) (hf : Measurable f) (c : Bool) :
    volume (fiber (lo f) c) = volume (fiber f c) := by
  cases c
  · have he : fiber f false = (fiber f true)ᶜ := by ext x; simp [fiber]
    rw [he, measure_compl (show MeasurableSet (fiber f true) from measurableSet_eq_fun hf measurable_const) (measure_ne_top _ _)]
    rw [show fiber (lo f) false = Ici (mass f) by ext; simp [fiber,lo],
      unitInterval.volume_Ici, ENNReal.ofReal_sub 1 (mass f).2.1, ENNReal.ofReal_one, measure_univ]
    simp [mass, measureReal_def, fiber]
  · rw [show fiber (lo f) true = Iio (mass f) by ext; simp [fiber,lo], unitInterval.volume_Iio]
    simp [mass, measureReal_def, fiber]

lemma aligned (f g : I → Bool) (hf : Measurable f) (hg : Measurable g) (c : Bool) :
    volume (fiber f c ∩ fiber g (!c)) ≤ volume (fiber (lo f) c ∩ fiber (hi g) (!c)) := by
  have ht : fiber (lo f) c ⊆ fiber (hi g) (!c) ∨ fiber (hi g) (!c) ⊆ fiber (lo f) c := by
    cases c
    · apply IsUpperSet.total <;> intro a b h <;> simp [fiber,lo,hi] <;> first | exact fun e => le_trans e h | exact fun e => lt_of_lt_of_le e h
    · apply IsLowerSet.total <;> intro a b h <;> simp [fiber,lo,hi] <;> first | exact fun e => h.trans e | exact fun e => h.trans_lt e
  rcases ht with h|h
  · rw [inter_eq_self_of_subset_left h, fiber_lo f hf]
    exact measure_mono inter_subset_left
  · rw [inter_eq_self_of_subset_right h, fiber_hi g hg]
    exact measure_mono inter_subset_right

lemma slice {n : ℕ} (i : Fin (n+1)) {s : Set (Fin (n+1) → I)} (hs : MeasurableSet s) :
    volume s = ∫⁻ y : Fin n → I, volume {x : I |
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => I) i).symm (x,y) ∈ s} := by
  have h := MeasurePreserving.symm _ (volume_preserving_piFinSuccAbove (fun _ => I) i)
  rw [← h.measure_preimage hs.nullMeasurableSet]
  exact Measure.prod_apply_symm (hs.preimage h.measurable)

def first (f : Rule) : Rule := fun p => hi (fun a => f (a,p.2)) p.1
def middle (f : Rule) : Rule := fun p => lo (fun b => f (p.1,b,p.2.2)) p.2.1
def last (f : Rule) : Rule := fun p => hi (fun c => f (p.1,p.2.1,c)) p.2.2

lemma first_meas {f : Rule} (hf : Measurable f) : Measurable (first f) :=
  hi_meas (X := I × I × I) (f := fun p a => f (a,p.2)) (g := Prod.fst)
    (hf.comp (show Measurable (fun p : (I × I × I) × I => (p.2,p.1.2)) by fun_prop)) measurable_fst
lemma middle_meas {f : Rule} (hf : Measurable f) : Measurable (middle f) :=
  lo_meas (X := I × I × I) (f := fun p b => f (p.1,b,p.2.2)) (g := fun p => p.2.1)
    (hf.comp (show Measurable (fun p : (I × I × I) × I => (p.1.1,p.2,p.1.2.2)) by fun_prop)) (by fun_prop)
lemma last_meas {f : Rule} (hf : Measurable f) : Measurable (last f) :=
  hi_meas (X := I × I × I) (f := fun p c => f (p.1,p.2.1,c)) (g := fun p => p.2.2)
    (hf.comp (show Measurable (fun p : (I × I × I) × I => (p.1.1,p.1.2.1,p.2)) by fun_prop)) (by fun_prop)
