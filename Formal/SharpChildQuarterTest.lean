module

public import SharpChildQuarter

@[expose] public section


/-! W13. The small second arm permits one fixed substitution at
.11. The first substitution retains the two low-width charges. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Child
variable {z f j A B x m : ℝ}

structure Tiny (z f j A B:ℝ) : Prop where
  fl : 0.17≤f
  fu : f≤0.295
  jl : 0.17≤j
  gap : f-j≤0.07
  signed : j-f≤0.08
  room : 0.387≤K z f j
  shell : 0.342≤k z f j
  a : A<0.007
  b : B<0.007
  first : A+0.12*(B/0.322)<0.0084
  short : A+0.12*(B/0.322)<0.12*(f-0.12)
  second : A+0.11*(B/0.277)<0.11*(f-0.11)

namespace Tiny
variable (w:Tiny z f j A B) (d:Shift z f j A B x m)
include w d
lemma trial : 0<V z f j A B 0.11 := by
  have hc : (K z f j-(j-f)-0.11)/j≤K z f j/0.17 :=
    le_trans (div_le_div_of_nonneg_right (by linarith only [w.gap]) d.jp.le)
      (div_le_div_of_nonneg_left d.kp'.le (by norm_num) w.jl)
  have he : A*C z f j 0.11 ≤ 0.007*(K z f j/0.11+K z f j/0.17) :=
    le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hc) d.ga)
      (mul_le_mul_of_nonneg_right w.a.le (by have := d.kp';positivity))
  norm_num at he
  unfold V
  rcases le_total f j with h|h
  · have hh : K z f j=k z f j+(j-f) := by unfold K k kw;rw [max_eq_right h];ring
    rw [delta,max_eq_right (sub_nonpos.mpr h)]
    linarith only [he,w.b,w.signed,w.shell,hh,mul_le_mul_of_nonneg_right w.fl d.kp.le]
  have hh : k z f j=K z f j-(f-j) := by unfold K k kw;rw [max_eq_left h];ring
  rw [delta,max_eq_left (sub_nonneg.mpr h),hh]
  linarith only [he,w.b,w.room,mul_le_mul_of_nonneg_right w.jl d.kp'.le,
    mul_le_mul w.gap (show f-0.11≤0.295-0.11 by linarith only [w.fu])
      (by linarith only [w.fl]) (by norm_num)]

theorem limit : x<0.065 ∧ x+B/(K z f j-x)<0.07 ∧ x+B/(K z f j-x)<f-0.12 := by
  let s := min 0.065 (min 0.07 (f-0.12)-B/0.322)
  have he : s≤0.065 := min_le_left ..
  have hu : s+B/0.322≤ min 0.07 (f-0.12) := by unfold s;exact add_le_of_le_sub_right (min_le_right ..)
  have h₀ : A<0.12*s := by
    unfold s
    rw [mul_min_of_nonneg _ _ (by norm_num)]
    refine lt_min (by linarith only [w.a]) ?_
    rw [mul_sub,mul_min_of_nonneg _ _ (by norm_num),lt_sub_iff_add_lt]
    exact lt_min (by linarith only [w.first]) w.short
  have hs : 0<s := pos_of_mul_pos_right (d.ga.trans_lt h₀) (by norm_num)
  have hk : s<K z f j := by linarith only [w.room,he]
  have hh : B/(K z f j-s)≤B/0.322 := div_le_div_of_nonneg_left d.gb (by norm_num)
    (by linarith only [w.room,he])
  have hg : A<G z f j B s := by
    have hu' := hu.trans (min_le_right ..)
    unfold G
    linarith only [h₀,mul_le_mul_of_nonneg_right (show 0.12≤f-s-B/(K z f j-s)
      by linarith only [hu',hh]) hs.le]
  have ht : A<G z f j B 0.11 := by
    have hu' := div_le_div_of_nonneg_left d.gb (by norm_num : (0:ℝ)<0.277)
      (show 0.277≤K z f j-0.11 by linarith only [w.room])
    unfold G
    linarith only [w.second,hu']
  have hx := d.early_pair hs (by linarith only [he] : s≤0.11) (by linarith only [w.room])
    (w.trial d) ht hg
  have ha := (d.bound hx hk).trans_le ((add_le_add le_rfl hh).trans hu)
  exact ⟨hx.trans_le he,lt_min_iff.mp ha⟩

#print axioms limit
end Tiny
end Colouring.Continuum.Residual.Localize.Child
