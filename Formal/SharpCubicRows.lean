module

public import SharpCubicBudget

@[expose] public section


/-! R11. Complete a square in the strip width. Both stages of
localization use this same inequality. -/
noncomputable section
namespace Colouring.Continuum.Residual.Cubic
variable {N z e κ h H : ℝ} {n : ℕ}

structure Row (n₀ z₀ ν d m:ℝ) : Prop where
  low : 3.70≤n₀
  zcap : z₀≤1/3
  nonneg : 0≤ν
  pos : 0<d
  wt : m∈Set.Icc (0:ℝ) 1
  min : 2*ν ≤ m*n₀
  dmin : 6*d ≤ n₀-z₀-1-2*0.068^2
  pay : 0.003*(1.068+z₀)^4/8+1.068*z₀^2/32 ≤ 0.053*(1-m)*((n₀-1)*(n₀-3)/8)

lemma coarse : Row 3.70 (1/3) 1 0.39 0.55 := by constructor <;> norm_num [Set.mem_Icc]
lemma fine : Row 3.90 0.165 1.74 0.45 0.893 := by constructor <;> norm_num [Set.mem_Icc]

def corr (H ν d:ℝ) := ν*H/16-H^2*(1+2*ν)^2/(64*(d+ν*H))
def A (H ν d:ℝ) := (3.92732*(1+H)-1)/32-H*(1+H)/16+corr H ν d
def P (H z ν d:ℝ) := Q₀-base H+0.02595*H-0.03537*(1+H+z)^4/8+
    z^2*(A H ν d+z*(1+H)/96)
def slope (H z ν d:ℝ) := 2*A H ν d*z+(1+H)*z^2/32-0.03537*(1+H+z)^3/2

variable {n₀ z₀ ν d m:ℝ} (b:Row n₀ z₀ ν d m)

include b in
lemma Row.square (hh : 0≤H) (z e:ℝ) :
    z^2*corr H ν d ≤ ν*H*(e-z/2)^2+H*z*(e-3*z/4)/4+d*(e-3*z/4)^2 := by
  have hp := add_pos_of_pos_of_nonneg b.pos (mul_nonneg b.nonneg hh)
  unfold corr
  field_simp
  linarith only [sq_nonneg (8*(d+ν*H)*(e-3*z/4)+H*z*(1+2*ν))]

namespace Inputs
variable (a:Inputs N z e κ h n)
include a b

lemma pay (hn:n₀≤N) (h₀:0.053≤H) :
    ν*H*(e-z/2)^2+(0.003*(1.068+z₀)^4/8+1.068*z₀^2/32)*(3.92732-N) ≤
      H*(B N-B 3.92732) := by
  have he := sub_nonneg.mpr a.upper_N
  have hh : 0≤H := by linarith only [h₀]
  have hw : 0≤B N-B 3.92732 := (div_nonneg (mul_nonneg
    (show 0≤N by linarith only [a.lo]) (sq_nonneg _)) (by norm_num : (0:ℝ)≤2)).trans a.budget
  have hm := b.min.trans (mul_le_mul_of_nonneg_left hn b.wt.1)
  have hc : ν*(e-z/2)^2 ≤ m*(B N-B 3.92732) := by
    linarith only [mul_le_mul_of_nonneg_left a.budget b.wt.1,mul_le_mul_of_nonneg_right hm
      (sq_nonneg (e-z/2))]
  have hs := mul_le_mul_of_nonneg_left (a.slope b.low hn)
    (mul_nonneg (show (0:ℝ)≤0.053 by norm_num) (sub_nonneg.mpr b.wt.2))
  linarith only [mul_le_mul_of_nonneg_left hc hh,hs,mul_le_mul_of_nonneg_right b.pay he,
    mul_le_mul_of_nonneg_right h₀ (mul_nonneg (sub_nonneg.mpr b.wt.2) hw)]

lemma row_G (hn:n₀≤N) (hz:z≤z₀) (h₀:0.053≤H) (h₁:H≤0.068) :
    Q N z e-Q₀+P H z ν d ≤ G N z e κ H := by
  have hh : 0≤H := by linarith only [h₀]
  have he := sub_nonneg.mpr a.upper_N
  have hc := mul_le_mul_of_nonneg_right (a.kappa_linear (b.low.trans hn))
    (pow_nonneg (show 0≤1+H+z by linarith only [hh,a.zp]) 4)
  have hx := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (show 0≤1+H+z by linarith only [hh,a.zp]) (show 1+H+z ≤ 1.068+z₀ by linarith only [h₁,hz])
      4) he
  have hy := mul_le_mul_of_nonneg_right (mul_le_mul (show 1+H≤1.068 by linarith only [h₁])
    (pow_le_pow_left₀ a.zp.le hz 2) (sq_nonneg _) (by norm_num)) he
  have hd := mul_le_mul_of_nonneg_right (a.D_floor hn hz hh h₁ b.dmin) (sq_nonneg (e-3*z/4))
  have hk := b.square hh z e
  have hb : 0.02595≤B 3.92732 := by norm_num [B]
  unfold P A G
  linarith only [a.pay b hn h₀,hc,hx,hy,hd,hk,mul_le_mul_of_nonneg_left hb hh]

#print axioms row_G
end Inputs
end Colouring.Continuum.Residual.Cubic
