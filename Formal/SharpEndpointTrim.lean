module

public import Mathlib

@[expose] public section


/-! P14. Rational supporting lines for the two scalar constraints.
These replace the interval cover in joint_rigidity_endpoint.py. -/

namespace Colouring.Sharp

lemma product_component {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ht : x+y+z=1) (hk : 0.03536 < x*y*z) : 0.254 < x ∧ x < 0.419 := by
  have h : 0.14144 < x*(1-x)^2 := by
    rw [show 1-x=y+z by linarith]
    linarith only [hk,mul_nonneg hx.le (sq_nonneg (y-z))]
  constructor
  · by_contra! h'
    have hh := mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ x^2-1.746*x+0.746^2 by
      linarith only [h',sq_nonneg x])
    linarith only [h,hh]
  · by_contra! h'
    have hh := mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ -x^2+1.581*x-0.581^2 by
      linarith only [h',mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ 1-x by linarith)])
    linarith only [h,hh]

private lemma affine_z {w z u : ℝ} (hw : 0 < w) (hz : 0 < z) (hu : 0 < u)
    (hk : 0.03536 < w*z*u) {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t)
    (h : x*y*t ≤ 0.03536) : 3*x*y*t < w*y*t+z*x*t+u*x*y := by
  have hh : 1 < (w/x)*(z/y)*(u/t) := by
    rw [div_mul_div_comm,div_mul_div_comm,lt_div_iff₀ (by positivity),one_mul]
    exact h.trans_lt hk
  suffices 3 < w/x+z/y+u/t by
    field_simp at this
    linarith only [this]
  generalize hs : w/x = s, hv : z/y = v, hr : u/t = r at *
  have hp : 0 < s := hs ▸ div_pos hw hx
  have hv' : 0 < v := hv ▸ div_pos hz hy
  have hr' : 0 < r := hr ▸ div_pos hu ht
  by_contra! h'
  have ha := mul_nonneg (show 0 ≤ 4-s by linarith) (sq_nonneg (s-1))
  have hb := mul_nonneg hp.le (sq_nonneg (v-r))
  have hc := mul_nonneg hp.le (mul_nonneg (show 0 ≤ 3-s-v-r by linarith)
    (show 0 ≤ 3-s+v+r by linarith))
  linarith only [ha,hb,hc,hh]

private lemma affine_b {w b : ℝ} (h : 1 ≤ w*(3-4*b+2*b^2))
    (hb : 0 ≤ b) (hb' : b ≤ 0.21) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 0.17) :
    3-4*c+2*c^2+4*(1-c)*(b-c) ≤ w*(3-4*c+2*c^2)^2 := by
  apply le_of_mul_le_mul_right _ (show 0 < 3-4*b+2*b^2 by linarith [sq_nonneg b])
  have ha := mul_le_mul_of_nonneg_right h (sq_nonneg (3-4*c+2*c^2))
  have hs := mul_nonneg (sq_nonneg (b-c)) (show 0 ≤ 4*b*c-4*b+2*c^2-8*c+5 by
    linarith only [hb',hc',mul_nonneg hb hc,sq_nonneg c])
  linarith only [ha,hs]

set_option maxHeartbeats 600000 in
theorem endpoint_trim {q t u b s : ℝ} (hu : u=1-q-t) (hs : 0<s) (hsb : s≤b)
    (hbt : b≤t) (htq : t<q) (hlim : s=b ∨ b<0.05)
    (hW : 1 ≤ (t+b)*(3-4*s+2*s^2)) (hk : 0.03536 < u*(t+b)*(q-b)) :
    0.251<t ∧ q<0.476 ∧ q-t<0.218 ∧ q-t<0.813*u ∧ b<0.168 := by
  have hw : 0 < t+b := by linarith
  have hz : 0 < q-b := by linarith
  have hu' : 0 < u := pos_of_mul_pos_left (pos_of_mul_pos_left
    (by linarith only [hk] : 0 < u*(t+b)*(q-b)) hz.le) hw.le
  have hk' : 0.03536 < (t+b)*(q-b)*u := by linarith only [hk]
  have hw' := (product_component hw hz hu' (by linarith) hk').2
  have hw0 : 1/3 < t+b := by
    linarith only [hW,mul_pos (mul_pos hw hs) (show 0 < 2-s by linarith)]
  have za := affine_z hw hz hu' hk' (x := 0.33333) (y := 0.40426) (t := 0.26240)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases hlim with rfl|hs'
  · have hh := @affine_b _ _ hW hs.le (by linarith)
    have bb := hh (c:=0.16732) (by norm_num) (by norm_num)
    have bc := hh (c:=0.14582) (by norm_num) (by norm_num)
    have bd := hh (c:=0.15789) (by norm_num) (by norm_num)
    have be := hh (c:=0.14790) (by norm_num) (by norm_num)
    have zc := affine_z hw hz hu' hk' (x := 0.40663) (y := 0.32929) (t := 0.26407)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have zd := affine_z hw hz hu' hk' (x := 0.41351) (y := 0.31515) (t := 0.27132)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have ze := affine_z hw hz hu' hk' (x := 0.40780) (y := 0.32717) (t := 0.26502)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨by linarith only [bb,hw'],by linarith only [hu,bc,zc,hw',hw0],
      by linarith only [hu,bd,zd,hw',hw0],by linarith only [hu,be,ze,hw',hw0],
      by linarith only [bb,hw']⟩
  · refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [hs',hw0,hw',hu,za]

#print axioms endpoint_trim
end Colouring.Sharp
