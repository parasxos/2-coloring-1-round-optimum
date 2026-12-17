module

public import SharpLowWidth
public import TreeOrdered

@[expose] public section


/-! M06 discharges the two C05 tests at the original contact and its
time reversal, including the high rectangle used by reflection. -/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open Colouring.Tree

variable {f : Rule} {τ : ℝ} {s : I}

theorem tail_of_ordered (hf : Measurable f) (ha : Alternating f)
    (ho : Optimal (2-2*τ) f) : ∀ᵐ p, TailTest τ f p :=
  ordered_response hf ho (fun _ => Ioi (lowerCut (flipOuter f)))
    (fun p => Ioi (upperTrace f p.2)) (measurableSet_Ioi.preimage measurable_snd)
    (measurableSet_lt (α := I) ((upperTrace_mono ha).measurable.comp measurable_fst.snd) measurable_snd)

theorem incoming_of_ordered (hf : Measurable f) (ho : Optimal (2-2*τ) f) :
    ∀ᵐ p, IncomingTest τ f p := by
  have hh := ordered_response hf ho (fun _ => univ) (fun _ => ∅)
    MeasurableSet.univ MeasurableSet.empty
  filter_upwards [hh] with p hp
  simpa only [IncomingTest,probReal_univ,measureReal_empty,mul_zero,add_zero,mul_one,
    setIntegral_univ,setIntegral_empty,sub_zero] using hp

theorem Onset.two_optimal (a : Onset τ f) :
    Optimal (2-2*τ) f ∧ Optimal (2-2*τ) (flipOuter f) := by
  refine ⟨(contact_response a.meas a.pos a.contact).1,
    (contact_response (flipOuter_meas a.meas) a.pos ?_).1⟩
  change Sharp.Contact gamma τ (M (Tree.reverse (event f))) (J (Tree.reverse (event f)))
  obtain ⟨_,m,j⟩ := reverse_moments (event_meas a.meas)
  rw [m,j]
  exact a.contact

theorem Onset.high_rectangle (a : Onset τ f) (hs : (s:ℝ) = 1-τ) :
    ∀ᵐ p : T, lowerCut (flipOuter f) < p.1 → p.2.1 < s →
      lowerCut f < p.2.2 → f p = true :=
  a.high_of_tests hs (tail_of_ordered a.meas a.alt a.two_optimal.1)
    (tail_of_ordered (flipOuter_meas a.meas) (flipOuter_alt a.alt) a.two_optimal.2)

theorem Onset.outer_caps (a : Onset τ f) :
    let q := (lowerCut f:ℝ)
    let t := (lowerCut (flipOuter f):ℝ)
    let d := 1-τ
    (∀ᵐ y : I, lowerCut f < y →
      1 - (upperTrace f y:ℝ) ≤ t + area (flipOuter f)/(t-d)) ∧
    (∀ᵐ x : I, lowerCut (flipOuter f) < x →
      1 - (upperTrace (flipOuter f) x:ℝ) ≤ q + area f/(q-d)) := by
  obtain ⟨_,_,hq,ht,_,hb,hb'⟩ := a.cuts
  have hr := a.no_ties.and a.response
  have hf' := flipOuter_meas a.meas
  have ha' := flipOuter_alt a.alt
  exact ⟨exterior_upper a.meas a.alt a.pos a.lt hr hb hq ht
    (tail_of_ordered a.meas a.alt a.two_optimal.1),
    exterior_upper hf' ha' a.pos a.lt (flipOuter_strict hr)
      (fun x y hx hy => hb' y x hy hx) ht hq (tail_of_ordered hf' ha' a.two_optimal.2)⟩

theorem Onset.inner_caps (a : Onset τ f) :
    let u := 1 - (lowerCut f:ℝ) - (lowerCut (flipOuter f):ℝ)
    (∀ᵐ y : I, y < lowerCut f → width f y ≤ u) ∧
    (∀ᵐ x : I, x < lowerCut (flipOuter f) → width (flipOuter f) x ≤ u) := by
  obtain ⟨hc,hc',hq,ht,_,hb,hb'⟩ := a.cuts
  have hr := a.no_ties.and a.response
  have hf' := flipOuter_meas a.meas
  have ha' := flipOuter_alt a.alt
  have hb'' : ∀ x y : I, (x:ℝ) < 1-τ → y < lowerCut (flipOuter f) →
      threshold (flipOuter f) (x,y) = 0 := fun x y hx hy => hb' y x hy hx
  refine ⟨low_width_bound a.meas a.alt a.pos (incoming_of_ordered a.meas a.two_optimal.1)
    hq ht hc hc' (low_cap a.meas a.alt a.pos a.lt hr hb hb'' ht),?_⟩
  have he := low_width_bound hf' ha' a.pos (incoming_of_ordered hf' a.two_optimal.2)
    ht hq hc' hc (low_cap hf' ha' a.pos a.lt (flipOuter_strict hr) hb'' hb hq)
  filter_upwards [he] with x hx
  intro h
  exact (hx h).trans_eq (sub_right_comm _ _ _)

#print axioms Onset.high_rectangle
#print axioms Onset.outer_caps
#print axioms Onset.inner_caps
end Colouring.Continuum
