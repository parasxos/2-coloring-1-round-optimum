module

public import StrictAdjacent

@[expose] public section

/-!
Z02. Simultaneous tie flip for a minimum-mean optimizer, expressed
as the weak lower level set of its incident sum.
-/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open Colouring.Tree

def flipTies (f : Rule) : Rule := fun x => if incident f x ≤ 1 then true else false
variable {f : Rule}

theorem flip_meas (hf : Measurable f) : Measurable (flipTies f) :=
  Measurable.ite (measurableSet_le (meas_incident hf) measurable_const)
    measurable_const measurable_const

theorem flip_alt (ha : Alternating f) : Alternating (flipTies f) := by
  intro a b c x y z hx hy hz
  have e : incident f (x,y,z) ≤ incident f (a,b,c) := by
    unfold incident
    exact add_le_add (show mass (prior f (x,y,z)) ≤ mass (prior f (a,b,c)) from
      mass_mono fun l => ha le_rfl hx hy)
      (show mass (after f (x,y,z)) ≤ mass (after f (a,b,c)) from
        mass_mono fun l => ha hy hz le_rfl)
  unfold flipTies
  split_ifs with h h' <;> first | decide | linarith

theorem flip_diff (hf : Measurable f) (h : Minimal 0 f) :
    diff f (flipTies f) =ᵐ[volume] {x | incident f x = 1}.indicator (1 : T → ℝ) := by
  have e := strict_response hf h
  norm_num at e
  filter_upwards [e] with x hx
  rcases lt_trichotomy (incident f x) 1 with a|a|a
  · simp [flipTies,diff,bit,hx.mpr a,a.le,a.ne]
  · have u : f x = false := by cases b : f x <;> simp_all
    simp [flipTies,diff,bit,u,a]
  · have u : f x = false := by
      cases b : f x
      · rfl
      · exact (lt_asymm a (hx.mp b)).elim
    simp [flipTies,diff,bit,u,a.not_ge,a.ne']

theorem flip_score (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    agreement volume (flipTies f) = agreement volume f := by
  have e := (variation 0 hf (flip_meas hf)).2
  have lin : (∫ x, linear 0 f (flipTies f) x) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [flip_diff hf h] with x hx
    by_cases eq : incident f x = 1 <;> simp [linear,hx,eq]
  have quad : (∫ x, interaction f (flipTies f) x) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [window_ae (flip_diff hf h),no_adjacent_ties hf ha h] with x hx he
    by_cases eq : incident f (x 0,x 1,x 2) = 1
    · simp [interaction,hx.2,he eq]
    · simp [interaction,hx.1,eq]
  simp only [lin,quad,tilt,point] at e
  linarith

theorem flip_best (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    Best 1 (event (flipTies f)) := by
  have e := flip_score hf ha h
  rw [agreement_event (flip_meas hf),agreement_event hf] at e
  intro s hs
  have u : 1*M s-J s ≤ 1*mean f-J (event f) := minimal_best hf h _ hs
  change _ ≤ 1*mean (flipTies f)-J (event (flipTies f))
  linarith only [e,u]

theorem flip_mean (hf : Measurable f) (h : Minimal 0 f) :
    mean (flipTies f) - mean f = volume.real {x | incident f x = 1} := by
  rw [← mean_change hf (flip_meas hf),integral_congr_ae (flip_diff hf h),
    integral_indicator_one (measurableSet_eq_fun (meas_incident hf) measurable_const)]

#print axioms flip_alt
#print axioms flip_best
#print axioms flip_mean
end Colouring.Continuum
