module

public import SharpMatchBinary

@[expose] public section


/-! K04. Direct polynomial positivity on the entire localized range.
A single expansion at K=.355 handles each endpoint in the strip variable.
The endpoint interpolation contributes a nonnegative concavity term. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Match
open Colouring.Matching
variable {N z h e κ H i j A B K D Q f x b :ℝ}

def loA (k:ℝ) := 0.6468+2*k^2
def loV (k z:ℝ) := 0.832*(k-0.104)+4*k*z
def lowerRoot (k:ℝ) := (1-k^2)*((k-0.323)^2-0.00007)*(3-0.646*k-k^2)/48
def margin (k z:ℝ) :=
  0.23^2*(loA k*loV k z-(loA k+loV k z)*(4*k/3)*(3.94*k-1+z))+
  32*(loA k+loV k z)*lowerRoot k

set_option maxHeartbeats 650000 in
private lemma endpoints (x:ℝ) (hl:-0.065≤x) (hu:x≤0.27) :
    0< margin (0.355+x) 0 ∧ 0< margin (0.355+x) 0.068 := by
  have hp:0≤x+0.065 := by linarith only [hl]
  have hm:0≤0.27-x := by linarith only [hu]
  have h₃:=mul_nonneg hp (sq_nonneg x)
  have h₄:=mul_nonneg (mul_nonneg hp hm) (sq_nonneg x)
  have h₅:=mul_nonneg hm (show 0≤x^4 by positivity)
  have h₇:=mul_nonneg hp (show 0≤x^6 by positivity)
  have h₆:0≤x^6:=by positivity
  have h₈:0≤x^8:=by positivity
  have h₃':=mul_nonneg hm (sq_nonneg x)
  unfold margin loA loV lowerRoot
  constructor <;> linarith only [h₃,h₄,h₅,h₇,h₆,h₈,h₃',sq_nonneg (x+0.01),sq_nonneg x]

lemma margin_pos (hk:0.29≤K) (hu:K≤0.625) (hz:0≤z) (ht:z≤0.068) :
    0< margin K z := by
  have h:=endpoints (K-0.355) (by linarith only [hk]) (by linarith only [hu])
  rw [add_sub_cancel] at h
  have ht' : 0≤0.068-z:=by linarith only [ht]
  have hh : 0 < (0.068-z)*margin K 0 + z*margin K 0.068 := by
    rcases hz.eq_or_lt with he|he
    · rw [←he,zero_mul,add_zero,sub_zero]
      exact mul_pos (by norm_num) h.1
    exact add_pos_of_nonneg_of_pos (mul_nonneg ht' h.1.le) (mul_pos he h.2)
  have he:0.068*margin K z=(0.068-z)*margin K 0+z*margin K 0.068+
      (16/3*0.23^2*0.068)*(K^2*(z*(0.068-z))) := by
    unfold margin loA loV lowerRoot
    ring
  linarith only [he,hh,mul_nonneg (sq_nonneg K) (mul_nonneg hz ht')]

lemma root_plane (hk:0.29≤K) (hu:K≤0.625) (hh:0≤H) (hq:8*Tree.gammaT≤Q) :
    lowerRoot K ≤ charge K H Q := by
  have hp : 0<K:=by linarith only [hk]
  have hb : 0≤1-K^2:=by linarith only [pow_le_pow_left₀ hp.le hu 2]
  have hr : 0≤3-0.646*K-K^2:=by linarith only [pow_le_pow_left₀ hp.le hu 2,hu]
  have hw : (K-0.323)^2-0.00007 ≤ (K-Tree.r)^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hk)
      (show 0≤0.323-Tree.r by linarith only [Tree.r_bounds.2]),
      sq_nonneg (Tree.r-0.323),Tree.r_bounds.1]
  refine le_trans ?_ (charge_lower hp (by linarith only [hu]) hh hq)
  unfold lowerRoot
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hw hb)
    (by linarith only [mul_le_mul_of_nonneg_right (show Tree.r≤0.323 by linarith only [Tree.r_bounds.2]) hp.le]) hr
    (mul_nonneg hb (sq_nonneg _))

#print axioms margin_pos
#print axioms root_plane
end Colouring.Continuum.Residual.Localize.Match
