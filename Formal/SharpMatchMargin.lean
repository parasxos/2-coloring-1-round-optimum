module

public import SharpMatchBinary

@[expose] public section


/-! W17. The positive area and displaced projection terms are kept
separate. These two homogeneous estimates pay the rest of the loss. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Match
open Colouring.Matching
variable {N z h e κ H i j A B K D Q f x b :ℝ}

lemma harm (d:ℝ) (hd:0≤d) (hu:d≤1) (hk:κ≤0.03545) (hq:Cubic.Q₀≤Q) :
    1/24 + κ*(1+d)^4/8 - d^3/24 - Q - 0.86*d^2/32 < 0.005 := by
  unfold Cubic.Q₀ at hq
  have he : d^4≤d^3 := by
    simpa only [pow_succ d 3,mul_one] using mul_le_mul_of_nonneg_left hu (pow_nonneg hd 3)
  have hh : 1/24 + κ*(1+d)^4/8 - d^3/24 - Q - 0.86*d^2/32 <
      -0.002 + 0.018*d - 0.019*d^3 := by
    linarith only [mul_le_mul_of_nonneg_right hk (pow_nonneg (add_nonneg zero_le_one hd) 4),
      hq,he,hd,sq_nonneg d,pow_nonneg hd 3]
  linarith only [hh,hu,mul_nonneg (sq_nonneg (d-0.56)) (show 0≤d+1.12 by linarith only [hd])]

lemma harm_scaled (hp:0<K) (hd:0≤D) (hu:D≤K) (hk:κ≤0.03545) (hq:Cubic.Q₀≤Q) :
    K^4/24 + κ*(K+D)^4/8 - K*D^3/24 - Q*K^4 - 0.86*K^2*D^2/32 < 0.005*K^4 := by
  have h:=harm (D/K) (by positivity) ((div_le_one hp).mpr hu) hk hq
  field_simp at h
  linarith only [h]

lemma p0_lower (hp:0<K) (hu:K≤0.58) (hv:2*H≤K) (hl:0.104≤H) (hh:H≤0.127)
    (hz:0≤z) (hn:3.90≤N) (D Q:ℝ) :
    charge K H Q + 0.86*K^2*D^2/32 ≤ P₀ K D H z N (charge K H Q) := by
  have ha:3.8*K^2≤N-3-2*H+2*K^2+4*z*K/3 := by
    linarith only [hn,hh,pow_le_pow_left₀ hp.le hu 2,mul_nonneg hz hp.le]
  have hb:1.12*K^2≤8*H*(K-H)+4*K*z+2*z^2 := by
    linarith only [mul_nonneg (show 0≤H-0.17*K by linarith only [hl,hu])
      (show 0≤K-0.17*K-H by linarith only [hv,hp]),sq_nonneg K,mul_nonneg hp.le hz,sq_nonneg z]
  have hs : 0.86*D^2 ≤ 3.8*z^2+1.12*(z-D)^2 := by
    linarith only [sq_nonneg (4.92*z-1.12*D),sq_nonneg D]
  unfold P₀
  linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg z),mul_le_mul_of_nonneg_right hb
    (sq_nonneg (z-D)),mul_le_mul_of_nonneg_left hs (sq_nonneg K)]

lemma root_margin (hp:0<K) (hu:K≤0.58) (hh:0≤H) (hq:8*Tree.gammaT≤Q)
    (hf:0.702-K≤2*f) :
    0.005*K^4 < charge K H Q + K*f^3/12 := by
  have hw:=charge_lower hp (show K≤1 by linarith only [hu]) hh hq
  have hl : 0.66 ≤ 1-K^2 := by linarith only [pow_le_pow_left₀ hp.le hu 2]
  have hx:2.2≤3-2*Tree.r*K-K^2 := by
    linarith only [pow_le_pow_left₀ hp.le hu 2,mul_le_mul_of_nonneg_right
      (show Tree.r≤0.323 by linarith only [Tree.r_bounds.2]) hp.le,hu]
  have he := mul_le_mul hl hx (by norm_num) (by linarith only [hl])
  have hm:0.66*2.2*(K-Tree.r)^2/48≤charge K H Q :=
    le_trans (by linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (K-Tree.r))]) hw
  rcases le_total K 0.385 with h|h
  · have hc : 0.41*K≤f := by linarith only [hf,h]
    linarith only [hm,sq_nonneg (K-Tree.r),pow_pos hp 4,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc 3) hp.le]
  have hc : 0.41*K^2 ≤ K-Tree.r := by
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu),h,Tree.r_bounds.2]
  linarith only [hm,pow_le_pow_left₀ (by positivity) hc 2,
    pow_pos hp 4,mul_nonneg hp.le (pow_nonneg (show 0≤f by linarith only [hf,hu]) 3)]

#print axioms p0_lower
#print axioms root_margin
end Colouring.Continuum.Residual.Localize.Match
