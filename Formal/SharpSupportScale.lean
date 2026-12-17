module

public import SharpSupportMargin

@[expose] public section


/-! W02. Return both strict arm comparisons and the separation
margin to the original length units. -/
noncomputable section
namespace Colouring.Continuum.Residual.Support

def Margins (u z h α β:ℝ) : Prop :=
  let i := α-h
  let j := β-h-z
  let W := Euler.rawW u z h α β 0.16
  let U₀ := u+2*h-α-β
  let G₀ := W/(i*j)
  2*(h+z)<β ∧ h+z<α ∧ h*i*(i-z)>z*(W/j) ∧ j*(h*j-z^2)>z*(W/i) ∧
  u-α-β-z^2/i>2*G₀/(2-G₀/U₀)

variable {u z h α β:ℝ}
lemma A_scale (hu:0<u) :
    A (z/u) (h/u) ((α-h)/u) ((β-h-z)/u) =
      Euler.rawW u z h α β 0.16/(α-h)/u^2 := by
  rw [A,Euler.raw_width hu]
  rw [div_div_eq_mul_div,div_right_comm]
  field_simp

lemma G_scale (hu:0<u) :
    G (z/u) (h/u) ((α-h)/u) ((β-h-z)/u) =
      Euler.rawW u z h α β 0.16/((α-h)*(β-h-z))/u := by
  rw [G,A_scale hu,div_div_eq_mul_div]
  field_simp

lemma scale (hu:0<u) (hi:h<α) (hj:h+z<β)
    (a:Valid (z/u) (h/u) ((α-h)/u) ((β-h-z)/u))
    (d:First (z/u) (h/u) ((α-h)/u) ((β-h-z)/u)) :
    Margins u z h α β := by
  have hp := sub_pos.mpr hi
  have hq : 0<β-h-z := by linarith only [hj]
  have hb := d.high
  have hl := a.long d
  have h₁ := a.margin d
  have h₂ := d.second
  have h₃ := a.separated d
  rw [G_scale hu] at h₁
  rw [A_scale hu] at h₂
  rw [G_scale hu,show U (z/u) (h/u) ((α-h)/u) ((β-h-z)/u) = (u+2*h-α-β)/u by
    unfold U m;field_simp;ring,div_div_div_cancel_right₀ hu.ne',
    show m (z/u) (h/u) ((β-h-z)/u) - (α-h)/u - (z/u)^2/((α-h)/u) =
      (u-α-β-z^2/(α-h))/u by unfold m;field_simp;ring,
    ← mul_div_assoc,div_right_comm,div_lt_div_iff_of_pos_right hu] at h₃
  unfold b at hb
  field_simp at hb hl h₁ h₂
  refine ⟨by linarith only [hb],by linarith only [hl],?_,?_,h₃⟩
  · field_simp
    linarith only [h₁]
  field_simp
  linarith only [h₂]

#print axioms scale
end Colouring.Continuum.Residual.Support
