module

public import SharpChildEndpoint

@[expose] public section


/-! W13. The larger shifted cuts permit the same two substitutions
in both orders. Split only the lower envelope for the shell loss. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Child
variable {z f j A B x m : ℝ}

structure Window (z f j A B : ℝ) : Prop where
  zmax : z<0.068
  fl : 0.25≤f
  jl : 0.18≤j
  ju : j≤0.457
  gap : f-j≤0.12
  room : 0.29<K z f j
  shell : 0.0879<k z f j
  ha : A<0.011
  hb : B<0.011
  sum : A+B<0.013

private lemma neg_div_le {a b d:ℝ} (ha:a≤0) (hb:0<b) (hd:b≤d) : a/b≤a/d := by
  rw [div_le_div_iff₀ hb (hb.trans_le hd)]
  exact mul_le_mul_of_nonpos_left hd ha

namespace Window
variable (w:Window z f j A B)
include w
lemma coeff : 1<C z f j 0.153 := by
  have he : k z f j ≤ K z f j-(j-f) := by
    unfold K k kw
    linarith only [le_max_right f j]
  have h₀ : (-0.0651)/0.18 ≤ (K z f j-(j-f)-0.153)/j :=
    (neg_div_le (by norm_num) (by norm_num) w.jl).trans
      (div_le_div_of_nonneg_right (by linarith only [he,w.shell]) (by linarith only [w.jl]))
  unfold C
  norm_num at h₀ ⊢
  linarith only [h₀,w.room]

lemma larger (h:f≤j) :
    0.002+0.011*C z f j 0.153 < f*k z f j-delta f j*(K z f j-0.153) := by
  have hh : K z f j = k z f j+(j-f) := by unfold K k kw;rw [max_eq_right h];ring
  have hv : (k z f j-0.153)/j ≤
      (k z f j-0.0879)/0.18+(0.0879-0.153)/0.457 := by
    have hu := neg_div_le (show 0.0879-(0.153:ℝ)≤0 by norm_num)
      (by linarith only [w.jl]) w.ju
    have hw := div_le_div_of_nonneg_left (sub_nonneg.mpr w.shell.le) (by norm_num) w.jl
    have ht := add_le_add hw hu
    rw [←add_div,sub_add_sub_cancel] at ht
    exact ht
  rw [delta,max_eq_right (sub_nonpos.mpr h),zero_mul,sub_zero,C,hh,add_sub_cancel_right]
  norm_num at hv ⊢
  linarith only [hv,w.shell,w.fl,w.ju,mul_le_mul_of_nonneg_right w.fl (show 0≤k z f j by linarith only [w.shell])]

private lemma compare_reverse (h:j≤f) {p u : ℝ} (hj:p≤j) (hp:0<p)
    (hu:u≤K z f j) (hv:0<p-0.011/0.153-0.011/p)
    (hs:0.12≤u) (ht:0.002+0.12*(p-0.033)<u*(p-0.011/0.153-0.011/p)) :
    0.002+0.011*C z f j 0.153 < f*k z f j-delta f j*(K z f j-0.153) := by
  have h₀ : k z f j = K z f j-(f-j) := by unfold K k kw;rw [max_eq_left h];ring
  have hc : (K z f j-(j-f)-0.153)/j ≤ K z f j/p := by
    refine le_trans (div_le_div_of_nonneg_right ?_ (hp.trans_le hj).le)
      (div_le_div_of_nonneg_left (by linarith only [w.room]) hp hj)
    linarith only [w.gap]
  have hm := mul_le_mul_of_nonneg_right hu
    (show 0≤j-0.011/0.153-0.011/p by linarith only [hv,hj])
  have hg : (f-j)*(f-0.153)≤0.12*(j-0.033) :=
    mul_le_mul w.gap (by linarith only [w.gap]) (by linarith only [w.fl]) (by norm_num)
  rw [delta,max_eq_left (sub_nonneg.mpr h),h₀,C]
  have hi : K z f j*(0.011/p) = 0.011*(K z f j/p) := by ring
  norm_num at ht hm hg hc hi ⊢
  linarith only [ht,hg,hm,hc,hi,mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hj)]

lemma smaller (h:j≤f) :
    0.002+0.011*C z f j 0.153 < f*k z f j-delta f j*(K z f j-0.153) := by
  have h₀ : 0.812-2*j < K z f j := by unfold K;linarith only [w.gap,w.zmax]
  rcases le_or_gt j 0.19 with hj|hj
  · exact w.compare_reverse h w.jl (by norm_num) (u:=0.432) (by linarith only [hj,h₀])
      (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt j 0.21 with hm|hm
  · exact w.compare_reverse h hj.le (by norm_num) (u:=0.392) (by linarith only [hm,h₀])
      (by norm_num) (by norm_num) (by norm_num)
  exact w.compare_reverse h hm.le (by norm_num) w.room.le (by norm_num) (by norm_num) (by norm_num)

lemma test : 0<V z f j A B 0.153 := by
  have he := (le_total f j).elim w.larger w.smaller
  unfold V
  linarith only [he,w.sum,mul_nonneg (sub_nonneg.mpr w.ha.le) (sub_nonneg.mpr w.coeff.le)]

#print axioms test
end Window
end Colouring.Continuum.Residual.Localize.Child
