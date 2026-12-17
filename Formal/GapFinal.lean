module

public import GapTests
public import TreeHighDeficit

@[expose] public section


/-! A01 and A02 applied to the two actual optimizers simultaneously. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Endpoint
open ZPlateau Intermediate Removal
variable {f g : Rule} {e X s m w : I} {k j : ℝ} (a : Endpoint f g e X s m)

include a
theorem small_cuts (hd : q f-t f ≤ 0.003) :
    0.365 < t f ∧ q f < 0.375 ∧ area f+area (flipOuter f) < 0.0013 := by
  obtain ⟨k,hk,_⟩ := binary_root
  obtain ⟨w,c⟩ := Intermediate.crossing a.active.sel
  have b := a.frame hk hd
  have ht : 0.288 < t f := by linarith only [b.low,hd]
  have hq : q f < 0.38 := by linarith only [b.high,hd]
  exact SmallGap.tests b (w:=(w:ℝ)) ⟨ht,c.lo,c.hi,hq,rfl,b.Ap,b.Bp,zero_le_one⟩
    ((curved hk c ht hq).trans (a.crossing_bill hk c ht hq (Or.inl rfl)))

theorem small_term (hd : q f-t f ≤ 0.003) :
    0.365 < t g ∧ q g < 0.375 ∧ area g+area (flipOuter g) < 0.0013 ∧
      Child.highLoss g (lowerCut g) (1-2*q g) ≤ 0.0000078 := by
  have h := a.small_cuts hd
  rw [← a.t_eq,← a.q_eq,← a.area_left,← a.area_right] at h
  exact ⟨h.1,h.2.1,h.2.2,a.high_deficit h.1 h.2.1 h.2.2
    (by rw [a.q_eq,a.t_eq]; exact hd)⟩

#print axioms small_cuts
#print axioms small_term
end Colouring.Continuum.Endpoint
