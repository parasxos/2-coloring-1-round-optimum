module

public import SharpEulerVerified
public import SharpEulerRaw
public import TreeEulerQuarter

@[expose] public section


/-! R11 and R12. Move the denominator and the one-quadratic
inequality back to the original cuts. -/
noncomputable section
namespace Colouring.Continuum.Residual.Euler

def rawR (u z h β:ℝ) := u^2*R (z/u) (h/u) ((β-h-z)/u)
structure Actual (u z h α β s:ℝ) : Prop where
  up : 0<u
  feas : Feasible (z/u) (h/u) s ((α-h)/u) ((β-h-z)/u)

variable {u z h α β s:ℝ}

lemma raw_width (hu:0<u) :
    rawW u z h α β s = u^3 * W (z/u) (h/u) s ((α-h)/u) ((β-h-z)/u) := by
  unfold rawW W C
  field_simp
  ring

lemma raw_b (hu:0<u) : b (z/u) (h/u) ((β-h-z)/u) = β/u := by
  unfold b;field_simp;ring

namespace Actual
variable (a:Actual u z h α β s)
include a

lemma hyp : 0<h ∧ h<z ∧ h<α ∧ h+z<β ∧ 0<β := by
  have hp := a.up
  have hh := a.feas.region.bounds.1
  have hz := a.feas.region.bounds.2.1
  have hi := a.feas.ipos
  have hj := a.feas.jpos
  field_simp at hh hz hi hj
  exact ⟨by linarith only [hh],hz,by linarith only [hi],by linarith only [hj],by linarith only [hh,hz,hj]⟩

lemma rpos : 0<rawR u z h β := mul_pos (pow_pos a.up 2) a.feas.positive

lemma delta : rawR u z h β*rawW u z h α β s < rawδ u z h β*β*(α-h) := by
  have hp := a.up
  have he := a.feas.strict
  rw [raw_b hp] at he
  rw [rawR,raw_width hp,rawδ]
  field_simp at he ⊢
  linarith only [he]

lemma d_eq : rawD u z h α β s =
    u*D (z/u) (h/u) s ((α-h)/u) ((β-h-z)/u) := by
  have hp := a.up
  have hc : 0<β-h-z := by linarith only [a.hyp.2.2.2.1]
  have hi := sub_pos.mpr a.hyp.2.2.1
  have hb : 0<β-h := by linarith only [hc,a.hyp.1,a.hyp.2.1]
  have hn : z/u*(1-(α-h)/u-(β-h-z)/u)-h/u*((β-h-z)/u) =
      (z*rawK u z h α β-h*(β-h-z))/u^2 := by unfold rawK;field_simp;ring
  have he : max ((z*rawK u z h α β-h*(β-h-z))/u^2) 0 =
      max (z*rawK u z h α β-h*(β-h-z)) 0/u^2 := by
    rcases le_total 0 (z*rawK u z h α β-h*(β-h-z)) with ht|ht
    · rw [max_eq_left ht,max_eq_left (div_nonneg ht (sq_nonneg u))]
    rw [max_eq_right ht,max_eq_right (div_nonpos_of_nonpos_of_nonneg ht (sq_nonneg u)),zero_div]
  rw [rawD,raw_width hp,D,hn,he,show (β-h-z)/u+z/u=(β-h)/u by field_simp;ring]
  unfold W C rawK
  field_simp
  ring

lemma quarter : u/4 < rawD u z h α β s := by
  rw [a.d_eq]
  linarith only [mul_lt_mul_of_pos_left
    (a.feas.region.denominator a.feas.ipos a.feas.jpos a.feas.total) a.up]

#print axioms quarter
end Actual
end Colouring.Continuum.Residual.Euler
