module

public import SharpChildProject

@[expose] public section


/-! W10 and W13. The upper correction and the shell comparison
control the displacement even if the two cuts occur in reverse order. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Child
variable {z f j A B x m P Q a b L M D : ℝ}

abbrev delta (f j:ℝ) := max (f-j) 0
abbrev k (z f j:ℝ) := kw z (max f j)

structure Shift (z f j A B x m:ℝ) : Prop where
  fp : 0<f
  jp : 0<j
  ga : 0≤A
  gb : 0≤B
  kp : 0<k z f j
  low : 0≤x
  high : x<K z f j
  small : 0≤ m
  below : m<j
  cost : m*x≤A
  value : (K z f j-x)*(f-x-m)≤B
  charge : f*k z f j-delta f j*(K z f j-x)-B-(K z f j-x+f)*A/j≤ m*(K z f j-x)

namespace Project
variable (p:Project z f j A B P Q a b L M D)
include p

theorem shift (hf:0<f) (hj:0<j) (ha:f<a) (hb:b≤j)
    (hA:0≤A) (hB:0≤B) (hk:0<k z f j) :
    Shift z f j A B (K z f j-(a-f)) (j-b) := by
  have hx : 0≤K z f j-(a-f) := by unfold K;linarith only [p.left.le,p.left.start]
  have hu := sub_pos.mpr ha
  have hv := p.value ha
  refine ⟨hf,hj,hA,hB,hk,hx,sub_lt_self _ hu,sub_nonneg.mpr hb,
    sub_lt_self _ p.right.pos,p.cost ha,?_,?_⟩
  · rw [sub_sub_cancel]
    linarith only [hv]
  rw [sub_sub_cancel,sub_add_cancel]
  rcases le_or_gt (K z f j-(a-f)) (delta f j) with hh|hh
  · have hs : f*k z f j≤(a-f)*(f-(K z f j-(a-f))+delta f j) := by
      have hw : k z f j ≤ a-f := by
        unfold k kw
        unfold delta K at hh
        rcases le_total f j with h|h
        · rw [max_eq_right h]
          rw [max_eq_right (sub_nonpos.mpr h)] at hh
          linarith only [hh,h]
        rw [max_eq_left h]
        rw [max_eq_left (sub_nonneg.mpr h)] at hh
        linarith only [hh]
      rw [mul_comm f]
      exact mul_le_mul hw (by linarith only [hh]) hf.le hu.le
    linarith only [hs,hv,div_nonneg (mul_nonneg p.left.pos.le hA) hj.le]
  have hx' : a<S z (max f j) := by
    unfold K delta at hh;unfold S
    rcases le_total f j with h|h
    · rw [max_eq_right h]
      rw [max_eq_right (sub_nonpos.mpr h)] at hh
      linarith only [hh]
    rw [max_eq_left h]
    rw [max_eq_left (sub_nonneg.mpr h)] at hh
    linarith only [hh]
  have hy : b<S z (max f j) := by
    unfold k kw at hk;unfold S
    linarith only [hk,hb,le_max_right f j]
  have he := p.shell hx' hy
  rw [max_eq_left hu.le,max_eq_right (sub_nonpos.mpr hb),max_eq_left ha.le,
    max_eq_right hb,mul_zero,zero_add] at he
  have ht := mul_le_mul_of_nonneg_right he p.left.pos.le
  rw [add_mul,div_mul_cancel₀ _ p.left.pos.ne',div_mul_eq_mul_div] at ht
  have hi : S z (max f j)=k z f j+j+delta f j := by
    unfold S k kw delta
    rcases le_total f j with h|h
    · rw [max_eq_right h,max_eq_right (sub_nonpos.mpr h)];ring
    rw [max_eq_left h,max_eq_left (sub_nonneg.mpr h)];ring
  change k z f j*a≤_ at ht
  rw [hi,mul_comm A] at ht
  linarith only [ht]

#print axioms shift
end Project
end Colouring.Continuum.Residual.Localize.Child
