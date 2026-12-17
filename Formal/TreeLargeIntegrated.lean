module

public import TreeLargeScale

@[expose] public section


/-! A13. The integrated comparison has degree four in the original
length units. The attained upper bound supplies its strict sign. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Scalar

variable {f g : Rule} {e X s m l : I}

set_option maxHeartbeats 600000 in
theorem to_integrated (a : Endpoint f g e X s m)
    (h : t f*Sharp.κ₀*(1-t f)*((1-t f)^2+(t f)^2) ≤
      (t f)^2*(u f*t f/3+u f*(q f-t f)/2)-(t f)^2*area f/2+
      (l:ℝ)*bCut f*((u f*(q f-t f)-area f)/2-u f*bCut f/3)+
      (t f-(l:ℝ))*(u f)^3*GD ((q f-t f)/u f)+
      (u f)^2*charge ((q f-t f)/u f)*area f) :
    Integrated (t f/u f) ((q f-t f)/u f) (area f/(u f)^2) (bCut f/u f) ((l:ℝ)/u f) := by
  have hp := upos a.active.sel
  have ht := tpos a.active.sel
  have ht' : 0 < 1-t f := by linarith only [a.active.proj.less,a.trim.2.1]
  have hh : t f*0.035366*(1-t f)*((1-t f)^2+(t f)^2) <
      t f*Sharp.κ₀*(1-t f)*((1-t f)^2+(t f)^2) :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left sharper ht) ht')
      (by positivity)
  have he : 1+t f/u f+(q f-t f)/u f = (1-t f)/u f := by
    field_simp
    unfold u
    ring
  unfold Integrated F
  rw [he]
  have hx := hh.trans_le h
  field_simp
  linarith only [hx]

#print axioms to_integrated
end Colouring.Continuum.Large
