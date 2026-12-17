module

public import SharpEulerData
public import TreeEulerDenom

@[expose] public section


/-! R11 and R12. Exact rational witnesses for the common denominator. -/
noncomputable section
namespace Colouring.Continuum.Residual.Euler
open Denom

private lemma first : Certificate 0.065 0.080 0.176 0.419 0.345 := by constructor <;> norm_num
private lemma second : Certificate 0.064 0.090 0.176 0.419 0.342 := by constructor <;> norm_num
private lemma third : Certificate 0.062 0.096 0.168 0.409 0.335 := by constructor <;> norm_num
private lemma fourth : Certificate 0.060 0.104 0.168 0.409 0.330 := by constructor <;> norm_num
private lemma fifth : Certificate 0.057 0.116 0.168 0.409 0.321 := by constructor <;> norm_num
private lemma sixth : Certificate 0.068 0.096 (105/676) 0.394 0.348 := by constructor <;> norm_num

theorem Region.denominator {z h s i j : ℝ} (a : Region z h s)
    (hi : 0 < i) (hj : 0 < j) (ht : i+j < 1-2*h-z) : 1/4 < D z h s i j := by
  rcases a with h₀|h₀|h₀|h₀|h₀|h₀ <;>
    rcases h₀ with ⟨hz,_,hh,_,rfl⟩
  · exact first.quarter hh hz hi hj ht
  · exact second.quarter hh hz hi hj ht
  · exact third.quarter hh hz hi hj ht
  · exact fourth.quarter hh hz hi hj ht
  · exact fifth.quarter hh hz hi hj ht
  · exact sixth.quarter hh hz hi hj ht

#print axioms Region.denominator
end Colouring.Continuum.Residual.Euler
