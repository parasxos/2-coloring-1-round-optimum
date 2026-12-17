module

public import DeleteContact
public import Target

@[expose] public section


/-! Exact scalar finish from diagonal.md, 8decf16. Only one side
of the complemented-child inequality is needed. -/
noncomputable section
namespace Colouring.Continuum.Diagonal
open Colouring.Tree

def poly (x : ℝ) := 4 + 6*x^2 + x*(x^2-3)*(x^3+3*x-1)

theorem parametrization {τ w : ℝ} (hw : 0 < w) (hu : 2*w < 1)
    (hb : w*w*(1-w-w+(1-τ)) - (1-τ)*(w*(1-w)+w*(1-w)) = 0) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ w=(1-x)/(2-x) ∧ τ=2/((2-x)*(1+x)) := by
  let x := (1-2*w)/(1-w)
  have hs : 0 < 1-w := by linarith
  have hx : 0 < x := div_pos (by linarith) hs
  have hx' : x < 1 := (div_lt_one hs).mpr (by linarith)
  have e : w*(1-2*w) = (1-τ)*(2-3*w) := by
    apply mul_left_cancel₀ hw.ne'
    linarith only [hb]
  have hw' : 0 < 2-x := by linarith
  have ha : x*(1-w) = 1-2*w := div_mul_cancel₀ _ hs.ne'
  refine ⟨x,hx,hx',(eq_div_iff hw'.ne').mpr (by linarith only [ha]),?_⟩
  apply (eq_div_iff (mul_pos hw' (by positivity)).ne').mpr
  apply mul_right_cancel₀ (pow_ne_zero 2 hs.ne')
  rw [show τ*((2-x)*(1+x))*(1-w)^2 = τ*(2*(1-w)-x*(1-w))*(1-w+x*(1-w)) by ring,ha]
  linarith only [e]

lemma coeff {τ w γ x : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hw : w=(1-x)/(2-x)) (ht : τ=2/((2-x)*(1+x)))
    (he : 2*(1/3+32*γ*τ^3)-τ-(1-τ)*(w*(1-w)+w*(1-w)) = 0) :
    γ = poly x/768 := by
  have h : 0 < 2-x := by linarith
  rw [hw,ht] at he
  field_simp at he
  unfold poly
  linarith only [he]

set_option maxHeartbeats 800000 in
lemma factor {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    contactGap (poly x/768) (1-2/((2-x)*(1+x))) ((1-x)/(2-x)) =
      x*(1-x)^3*(x^3+3*x-1)/(6*(2-x)^4*(1+x)) := by
  have h : 0 < 2-x := by linarith
  unfold contactGap
  simp only [sub_sub_cancel]
  field_simp
  unfold poly
  ring

lemma force {x : ℝ} (hx : 0 < x) (hx' : x < 1) (hg : gammaT ≤ poly x/768)
    (hp : x^3+3*x ≤ 1) : x = r := by
  have hr : r < 1/3 := by linarith [r_bounds.2]
  have hl : 0 < r := by linarith [r_bounds.1]
  have hxr : x ≤ r := by
    by_contra! h
    linarith only [hp,r_eq,pow_le_pow_left₀ hl.le h.le 3,h]
  have ha : 3+r^2+r*x+x^2 ≤ 3+1/3 := by
    linarith only [pow_le_pow_left₀ hl.le hr.le 2,pow_le_pow_left₀ hx.le
      (hxr.trans hr.le) 2,mul_le_mul hr.le (hxr.trans hr.le) hx.le (by norm_num)]
  have he : x*(3-x^2)*(3+r^2+r*x+x^2) ≤ x*3*(3+1/3) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hx.le) ha
      (by positivity) (by positivity)
  have hb : 0 < 6*(r+x)-x*(3-x^2)*(3+r^2+r*x+x^2) := by linarith only [he,hxr,hx]
  have id : 768*gammaT-poly x = (r-x)*(6*(r+x)-x*(3-x^2)*(3+r^2+r*x+x^2)) := by
    rw [gamma_eq]
    unfold poly
    linear_combination x*(3-x^2)*r_eq
  exact hxr.antisymm (le_of_not_gt fun h => by
    have := mul_pos (sub_pos.mpr h) hb
    linarith only [this,id,hg])

theorem finish {τ w γ : ℝ} (hw : 0 < w) (hu : 2*w < 1) (hg : gammaT ≤ γ)
    (hb : w*w*(1-w-w+(1-τ)) - (1-τ)*(w*(1-w)+w*(1-w)) = 0)
    (he : 2*(1/3+32*γ*τ^3)-τ-(1-τ)*(w*(1-w)+w*(1-w)) = 0)
    (hp : contactGap γ (1-τ) w ≤ 0) :
    γ = gammaT ∧ w=(1-r)/(2-r) ∧ τ=2/((2-r)*(1+r)) := by
  obtain ⟨x,hx,hx',h₁,h₂⟩ := parametrization hw hu hb
  have hc := coeff hx hx' h₁ h₂ he
  rw [hc,h₁,h₂,factor hx hx'] at hp
  have h : 0 < 2-x := by linarith
  have h₃ := (div_le_iff₀ (by positivity)).mp hp
  rw [zero_mul] at h₃
  have h₄ : x^3+3*x-1 ≤ 0 := nonpos_of_mul_nonpos_right h₃
    (mul_pos hx (pow_pos (sub_pos.mpr hx') 3))
  rw [hc] at hg
  have hxr := force hx hx' hg (by linarith)
  subst x
  refine ⟨?_,h₁,h₂⟩
  rw [hc,gamma_eq,poly,r_eq]
  ring

end Colouring.Continuum.Diagonal
#print axioms Colouring.Continuum.Diagonal.finish
