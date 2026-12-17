module

public import Compression

@[expose] public section

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

def crossing (f g : Rule) (c : Bool) : Set Q :=
  {x | f (x 0,x 1,x 2) = c ∧ g (x 1,x 2,x 3) = !c}

lemma crossing_meas {f g : Rule} (hf : Measurable f) (hg : Measurable g) (c : Bool) :
    MeasurableSet (crossing f g c) :=
  (measurableSet_eq_fun (hf.comp (show Measurable fun x : Q => (x 0,x 1,x 2) by fun_prop))
    measurable_const).inter
    (measurableSet_eq_fun (hg.comp (show Measurable fun x : Q => (x 1,x 2,x 3) by fun_prop))
      measurable_const)

lemma gain {f : Rule} (hf : Measurable f) (c : Bool) :
    volume (crossing f f c) ≤
    volume (crossing (last (middle (first f))) (last (middle (first f))) c) := by
  let u := first f
  let v := middle u
  let w := last v
  have hu : Measurable u := first_meas hf
  have hv : Measurable v := middle_meas hu
  have hw : Measurable w := last_meas hv
  calc
    _ = volume (crossing u f c) := by
      rw [slice 0 (crossing_meas hf hf c), slice 0 (crossing_meas hu hf c)]
      apply lintegral_congr
      intro y
      let F := fun a : I => f (a,y 0,y 1)
      change volume {a | F a = c ∧ f (y 0,y 1,y 2) = !c} =
        volume {a | hi F a = c ∧ f (y 0,y 1,y 2) = !c}
      by_cases h : f (y 0,y 1,y 2) = !c
      · simp only [h, and_true]
        exact (fiber_hi F (hf.comp (show Measurable fun a : I => (a,y 0,y 1) by fun_prop)) c).symm
      · simp [h]
    _ ≤ volume (crossing v u c) := by
      rw [slice 1 (crossing_meas hu hf c), slice 1 (crossing_meas hv hu c)]
      apply lintegral_mono
      intro y
      exact aligned (fun b => u (y 0,b,y 1)) (fun b => f (b,y 1,y 2))
        (hu.comp (show Measurable fun b : I => (y 0,b,y 1) by fun_prop))
        (hf.comp (show Measurable fun b : I => (b,y 1,y 2) by fun_prop)) c
    _ ≤ volume (crossing w v c) := by
      rw [slice 2 (crossing_meas hv hu c), slice 2 (crossing_meas hw hv c)]
      apply lintegral_mono
      intro y
      have h := aligned (fun d => u (y 1,d,y 2)) (fun d => v (y 0,y 1,d))
        (hu.comp (show Measurable fun d : I => (y 1,d,y 2) by fun_prop))
        (hv.comp (show Measurable fun d : I => (y 0,y 1,d) by fun_prop)) (!c)
      rw [Bool.not_not, inter_comm, inter_comm (fiber (lo _) _)] at h
      exact h
    _ = volume (crossing w w c) := by
      rw [slice 3 (crossing_meas hw hv c), slice 3 (crossing_meas hw hw c)]
      apply lintegral_congr
      intro y
      let F := fun d : I => v (y 1,y 2,d)
      change volume {d | w (y 0,y 1,y 2) = c ∧ F d = !c} =
        volume {d | w (y 0,y 1,y 2) = c ∧ hi F d = !c}
      by_cases h : w (y 0,y 1,y 2) = c
      · simp only [h, true_and]
        exact (fiber_hi F (hv.comp (show Measurable fun d : I => (y 1,y 2,d) by fun_prop)) (!c)).symm
      · simp [h]

def compress (f : Rule) := last (middle (first f))
def Alternating (f : Rule) := ∀ ⦃a b c x y z : I⦄,
  a ≤ x → y ≤ b → c ≤ z → f (a,b,c) ≤ f (x,y,z)

lemma shape (f : Rule) : Alternating (compress f) := by
  intro a b c x y z ha hb hc
  apply hi_mono _ hc
  intro d
  apply lo_mono _ hb
  intro e
  exact hi_mono le_rfl ha

theorem improvement {f : Rule} (hf : Measurable f) :
    agreement volume (compress f) ≤ agreement volume f := by
  have hw : Measurable (compress f) := last_meas (middle_meas (first_meas hf))
  rw [agreement_eq_probability _ hw, agreement_eq_probability _ hf]
  have key (g : Rule) : {x : Q | g (x 0,x 1,x 2) = g (x 1,x 2,x 3)} =
      (crossing g g true ∪ crossing g g false)ᶜ := by
    ext x
    cases h : g (x 0,x 1,x 2) <;> cases k : g (x 1,x 2,x 3) <;> simp [crossing,h,k]
  have dis (g : Rule) : Disjoint (crossing g g true) (crossing g g false) := by
    exact disjoint_left.mpr fun _ h h' => (show true ≠ false by decide) (h.1.symm.trans h'.1)
  have both {g : Rule} (h : Measurable g) :=
    (crossing_meas h h true).union (crossing_meas h h false)
  rw [key, key, measureReal_compl (both hw), measureReal_compl (both hf),
    measureReal_union (dis _) (crossing_meas hw hw false),
    measureReal_union (dis _) (crossing_meas hf hf false)]
  exact sub_le_sub_left (add_le_add (ENNReal.toReal_mono (measure_ne_top _ _) (gain hf true))
    (ENNReal.toReal_mono (measure_ne_top _ _) (gain hf false))) _
