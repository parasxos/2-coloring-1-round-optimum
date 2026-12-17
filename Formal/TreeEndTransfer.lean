module

public import TreeEndpoints
public import SharpTradeTrace
public import SharpEndpointTrim

@[expose] public section


/-! Endpoint data invariant under replacement of the terminal class. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open ZPlateau
variable {f g : Rule} {e X s m : I}

private lemma trace_cut_eq (h : ∀ᵐ i, upperTrace g i = upperTrace f i) : upperCut g = upperCut f := by
  apply measureReal_congr
  filter_upwards [h] with i hi
  simp [hi]

private lemma trace_extra_eq (h : ∀ᵐ i, upperTrace g i = upperTrace f i) : upperExtra g = upperExtra f := by
  have he : highRank g = highRank f := Subtype.ext (trace_cut_eq h)
  change (∫ x in Iio (highRank g), max ((upperTrace g x:ℝ)-upperCut g) 0) = _
  rw [he,trace_cut_eq h]
  apply setIntegral_congr_ae measurableSet_Iio
  filter_upwards [h] with i hi
  simp [hi]

namespace EndTrial
variable (a : EndTrial f g e X s m)
include a

lemma upper : upperCut g = upperCut f := trace_cut_eq a.trace
lemma upperDual : upperCut (flipOuter g) = upperCut (flipOuter f) := trace_cut_eq a.dual
lemma a_eq : aCut g = aCut f := by rw [aCut,a.upper]; rfl
lemma b_eq : bCut g = bCut f := by rw [bCut,a.upperDual]; rfl
lemma q_eq : q g = q f := congrArg Subtype.val a.left
lemma t_eq : t g = t f := congrArg Subtype.val a.right
lemma short : (s:ℝ) ≤ bCut f :=
  (show (s:ℝ) ≤ 1-(m:ℝ) from a.sm).trans (sub_le_sub_left a.active.above 1)
lemma extra : upperExtra g = upperExtra f := trace_extra_eq a.trace
lemma extraDual : upperExtra (flipOuter g) = upperExtra (flipOuter f) := trace_extra_eq a.dual
lemma kh_eq : KH g = KH f := by
  apply congrArg₂ (·+·)
  · exact integral_congr_ae (a.trace.mono fun _ h => congrArg Subtype.val h)
  exact integral_congr_ae (a.dual.mono fun _ h => congrArg Subtype.val h)
lemma ki_eq : KI g = KI f := by
  let c := a.active.sel
  let d := a.term.sel
  rw [KI,KI,lower_trace_mass d.meas d.alt d.min,lower_trace_mass c.meas c.alt c.min,
    lower_trace_mass (flipOuter_meas d.meas) (flipOuter_alt d.alt) (flipOuter_minimal d.meas d.min),
    lower_trace_mass (flipOuter_meas c.meas) (flipOuter_alt c.alt) (flipOuter_minimal c.meas c.min),
    a.left,a.right]
  apply congrArg₂ (·+·)
  · apply setIntegral_congr_ae measurableSet_Iio
    filter_upwards [a.trace] with i hi
    simp [hi]
  apply setIntegral_congr_ae measurableSet_Iio
  filter_upwards [a.dual] with i hi
  simp [hi]

end EndTrial

theorem Endpoint.trim (a : Endpoint f g e X s m) :
    0.251<t f ∧ q f<0.476 ∧ q f-t f<0.218 ∧ q f-t f<0.813*u f ∧ bCut f<0.168 := by
  have h := a.active.proj.budgets a.active.sel
  exact Sharp.endpoint_trim rfl a.init.pos a.short a.low.le h.order a.small a.bound
    (h.kv.trans_le h.charge)

#print axioms Endpoint.trim
end Colouring.Continuum
