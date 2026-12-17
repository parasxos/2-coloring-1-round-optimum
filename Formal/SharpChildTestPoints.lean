module

public import SharpChildShift

@[expose] public section


/-! W10 and W13. The upper test is monotone in the substitution.
For the second test, the slope of a chord decreases with either
endpoint. This proof includes the case of zero displacement. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Child
variable {z f j A B x m s y : ℝ}

def G (z f j B x:ℝ) := x*(f-x-B/(K z f j-x))
def C (z f j x:ℝ) := K z f j/x+(K z f j-(j-f)-x)/j
def V (z f j A B x:ℝ) := f*k z f j-delta f j*(K z f j-x)-B-A*C z f j x

namespace Shift
variable (d:Shift z f j A B x m)
include d
lemma kp' : 0<K z f j := d.low.trans_lt d.high

lemma charge_upper (hx:0<x) : V z f j A B x ≤ 0 := by
  have hh := mul_le_mul_of_nonneg_right ((le_div_iff₀ hx).mpr d.cost)
    (sub_nonneg.mpr d.high.le)
  unfold V C
  have he := d.charge.trans hh
  have hw : A/x*(K z f j-x)+(K z f j-x+f)*A/j =
      A*(K z f j/x+(K z f j-(j-f)-x)/j) := by
    have hj := d.jp
    field_simp
    ring
  linarith only [he,hw]

lemma volume_upper : G z f j B x ≤ A := by
  have hh := (le_div_iff₀ (sub_pos.mpr d.high)).mpr ((mul_comm _ _).trans_le d.value)
  unfold G
  linarith only [mul_le_mul_of_nonneg_left hh d.low,d.cost]

lemma early (hs:0<s) (hv:0<V z f j A B s) : x<s := by
  by_contra! h
  have hx := hs.trans_le h
  have hh : C z f j x≤C z f j s := by
    unfold C
    exact add_le_add (div_le_div_of_nonneg_left d.kp'.le hs h)
      (div_le_div_of_nonneg_right (sub_le_sub_left h _) d.jp.le)
  have he := d.charge_upper hx
  unfold V at he hv
  linarith only [he,hv,mul_le_mul_of_nonneg_left hh d.ga,
    mul_le_mul_of_nonneg_left h (show 0≤delta f j from le_max_right _ _)]

omit d in
private lemma chord {p q:ℝ} (hp:p<K z f j) (hq:q<K z f j) :
    G z f j B q - G z f j B p =
      (q-p)*(f-q-p-K z f j*B/((K z f j-p)*(K z f j-q))) := by
  have hh := sub_pos.mpr hp
  have hh' := sub_pos.mpr hq
  unfold G
  field_simp
  ring

lemma early_pair (hs:0<s) (hy:s≤y) (hk:y<K z f j) (hv:0<V z f j A B y)
    (hg:A<G z f j B y) (hs':A<G z f j B s) : x<s := by
  by_contra! h
  have hx := d.early (hs.trans_le hy) hv
  have he : f-x-s < K z f j*B/((K z f j-s)*(K z f j-x)) := by
    by_contra! hh
    have hp := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hh)
    rw [←chord (hy.trans_lt hk) d.high] at hp
    linarith only [hp,d.volume_upper,hs']
  have hu : f-y-x < K z f j*B/((K z f j-x)*(K z f j-y)) := by
    refine lt_of_lt_of_le ((show f-y-x≤f-x-s by linarith only [hy]).trans_lt he) ?_
    apply div_le_div_of_nonneg_left (mul_nonneg d.kp'.le d.gb)
      (mul_pos (sub_pos.mpr d.high) (sub_pos.mpr hk))
    rw [mul_comm (K z f j-s)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hy _) (sub_nonneg.mpr d.high.le)
  have hw := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.le) (sub_nonpos.mpr hu.le)
  rw [←chord d.high hk] at hw
  linarith only [hw,d.volume_upper,hg]

#print axioms early_pair
end Shift
end Colouring.Continuum.Residual.Localize.Child
