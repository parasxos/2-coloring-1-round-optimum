module

public import TreeWeightedValid

@[expose] public section


/-! W15. Convert from the uniform probability coordinates to the
length units of the parent comparison. -/

noncomputable section
namespace Colouring.Weighted.Top

def dilate (d : Top) (a : ℝ) : Top where
  a := a*d.a
  c := a*d.c
  q := a*d.q
  t := a*d.t
  b := a*d.b
  x := a*d.x
  A := a^2*d.A
  B := a^2*d.B
  P := a*d.P
  clip := a^2*d.clip
  low := a^2*d.low
  full := a^2*d.full
  Z := a^2*d.Z
  Y := a^3*d.Y

variable (d : Top) (a : ℝ)

lemma dilate_G : (d.dilate a).G = a^2*d.G := by
  simp only [G,dilate]
  ring

lemma dilate_top : (d.dilate a).top = a^3*d.top := by
  simp only [top,central,leftCost,rightCost,f,p,v,dilate]
  ring

theorem Valid.dilate {d : Top} (h : d.Valid) {a : ℝ} (ha : 0 < a) : (d.dilate a).Valid := by
  have ha₂ := sq_nonneg a
  have ha₃ := pow_nonneg ha.le 3
  refine ⟨mul_pos ha h.bp,?_,mul_nonneg ha₂ h.ap,mul_nonneg ha₂ h.Bp,mul_nonneg ha.le h.pp,
    mul_le_mul_of_nonneg_left h.clip_le ha₂,?_,?_,?_,?_,?_,?_⟩
  · simp only [j,Top.dilate,← mul_sub]
    exact mul_lt_mul_of_pos_left h.below ha
  · simp only [Top.dilate]
    linarith only [mul_le_mul_of_nonneg_left h.low_le ha₂]
  · simp only [Top.dilate]
    linarith only [mul_le_mul_of_nonneg_left h.low_ge ha₂]
  · simp only [Top.dilate,h.layer]
    ring
  · simp only [Top.dilate,h.total,v]
    ring
  · rw [dilate_G]
    simp only [Top.dilate]
    linarith only [mul_le_mul_of_nonneg_left h.cap ha₃]
  rw [dilate_top]
  exact mul_nonneg ha₃ h.sign

#print axioms Valid.dilate
end Colouring.Weighted.Top

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Colouring.Weighted

variable {f : Rule} {c L M : I} {P : ℝ}

namespace TerminalData
variable (h : TerminalData f c L M P)
include h

theorem length_valid {a : ℝ} (ha : 0 < a)
    (ht : 0 ≤ a^3*(upperProduct c f-upperLoss c f-upperLoss c (flipOuter f))) :
    ((data f c L M P).dilate a).Valid :=
  (h.valid (nonneg_of_mul_nonneg_right ht (pow_pos ha 3))).dilate ha

theorem length_top (a : ℝ) : ((data f c L M P).dilate a).top =
    a^3*(upperProduct c f-upperLoss c f-upperLoss c (flipOuter f)) := by
  rw [Top.dilate_top,h.top_eq]

#print axioms length_valid
#print axioms length_top
end TerminalData
end Colouring.Continuum.WeightedLayer
