module

public import SharpCubicRanges

@[expose] public section


/-! R11. Neither arm of the missing rectangle can be short.
Monotonicity is checked by explicit difference identities. -/
noncomputable section
namespace Colouring.Continuum.Residual.Cubic
variable {N z e κ h H x Z α β : ℝ} {n : ℕ}

def L (h z:ℝ) := h*(h+z)+0.1716*z^2-z*(1-2*h-2*z)^2/4

lemma left_positive (h₀:0.057≤H) (h₁:H≤h) (h₂:h≤0.068)
    (z₀:0.080≤Z) (z₁:Z≤z) (z₂:z≤0.145) (hl:0<L H Z) : 0<L h z := by
  have he : L H z ≤ L h z := by
    have hu := mul_le_mul h₁ (add_le_add_left h₁ z) (by linarith only [h₀,z₀,z₁])
      (by linarith only [h₀,h₁])
    have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (show 0≤1-2*h-2*z by linarith only [h₂,z₂])
      (show 1-2*h-2*z≤1-2*H-2*z by linarith only [h₁]) 2)
      (show 0≤z by linarith only [z₀,z₁])
    unfold L
    linarith only [hu,hv]
  have hs : 0.16 ≤ z+Z := by linarith only [z₀,z₁]
  have ht : z+Z ≤ 0.29 := by linarith only [z₁,z₂]
  have hk : 0 ≤ H-(1-2*H)^2/4+(0.1716+1-2*H)*(z+Z)-(z^2+z*Z+Z^2) := by
    have hw := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ht)
    linarith only [h₀,hw,hs,
      mul_nonneg (show 0≤0.068-H by linarith only [h₁,h₂])
        (show 0≤z+Z by linarith only [hs]),
      pow_le_pow_left₀ (show 0≤1-2*H by linarith only [h₁,h₂])
        (show 1-2*H≤1-2*0.057 by linarith only [h₀]) 2,
      mul_nonneg (show 0≤z by linarith only [z₀,z₁]) (show 0≤Z by linarith only [z₀])]
  unfold L at *
  linarith only [hl,he,mul_nonneg (sub_nonneg.mpr z₁) hk]

lemma Cutoffs.left (b:Cutoffs z h) (hh:h≤0.068) : 0<L h z := by
  rcases le_total z 0.090 with h₁|h₁
  · exact left_positive (by norm_num) (b.first h₁).le hh (by norm_num) b.zmin.le b.zmax.le
      (by norm_num [L])
  rcases le_total z 0.096 with h₂|h₂
  · exact left_positive (by norm_num) (b.second h₂).le hh (by norm_num) h₁ b.zmax.le
      (by norm_num [L])
  rcases le_total z 0.104 with h₃|h₃
  · exact left_positive (by norm_num) (b.third h₃).le hh (by norm_num) h₂ b.zmax.le
      (by norm_num [L])
  rcases le_total z 0.109 with h₄|h₄
  · exact left_positive (by norm_num) (b.fourth h₄).le hh (by norm_num) h₃ b.zmax.le
      (by norm_num [L])
  rcases le_total z 0.116 with h₅|h₅
  · exact left_positive (by norm_num) (b.fifth h₅).le hh (by norm_num) h₄ b.zmax.le
      (by norm_num [L])
  rcases le_total z 0.123 with h₆|h₆
  · exact left_positive (by norm_num) (b.sixth h₆).le hh (by norm_num) h₅ b.zmax.le
      (by norm_num [L])
  exact left_positive (by norm_num) b.seventh.le hh (by norm_num) h₆ b.zmax.le
    (by norm_num [L])

lemma Cutoffs.right (b:Cutoffs z h) (hh:h≤0.068) :
    (z-h)*(1-3*h)^2/4<h*(h+z)+0.1716*z^2 := by
  have he := mul_le_mul b.seventh.le (add_le_add_left b.seventh.le z)
    (by linarith only [b.zmin]) (by linarith only [b.seventh])
  have ht := mul_le_mul (show z-h≤z-0.057 by linarith only [b.seventh])
    (pow_le_pow_left₀ (show 0≤1-3*h by linarith only [hh])
      (show 1-3*h≤1-3*0.057 by linarith only [b.seventh]) 2)
    (sq_nonneg _) (by linarith only [b.zmin])
  linarith only [he,ht,sq_nonneg (z-0.145),b.zmax]

lemma fixed_arm {x y w M:ℝ} (hx:0<x) (hu:x≤M) (hm:3*M≤x+y+w) :
    x*y*w ≤ M*(x+y+w-M)^2/4 := by
  have he : 0 ≤ (y+w)^2-2*M*(y+w)+M^2-M*x := by
    have ht : M ≤ y+w-M := by linarith only [hu,hm]
    have hp := hx.le.trans hu
    linarith only [pow_le_pow_left₀ hp ht 2,mul_le_mul_of_nonneg_left hu hp]
  linarith only [mul_nonneg (sub_nonneg.mpr hu) he,mul_nonneg hx.le (sq_nonneg (y-w))]

theorem Inputs.arms (a:Inputs N z e κ h n) (hh:h≤0.068)
    (ha:h<α) (hb:h+z<β) (hm:h*(h+z)+e*(z-e) ≤ (α-h)*(β-h-z)*(1-α-β)) :
    h+z ≤ α ∧ 2*z ≤ β := by
  have b := a.cutoffs hh
  constructor
  · by_contra! h₁
    have he := fixed_arm (sub_pos.mpr ha) (M:=z) (by linarith only [h₁])
      (y:=β-h-z) (w:=1-α-β) (by linarith only [hh,b.zmax])
    have hl := b.left hh
    unfold L at hl
    linarith only [a.payment hh,hl,he,hm]
  by_contra! h₁
  have he := fixed_arm (show 0<β-h-z by linarith only [hb]) (M:=z-h) (by linarith only [h₁])
    (y:=α-h) (w:=1-α-β) (by linarith only [b.seventh,b.zmax])
  have hg := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (show 0≤1-h-2*z by linarith only [hh,b.zmax])
    (show 1-h-2*z≤1-3*h by linarith only [hh,b.zmin]) 2)
    (show 0≤z-h by linarith only [hh,b.zmin])
  linarith only [a.payment hh,b.right hh,he,hm,hg]

#print axioms Inputs.arms
end Colouring.Continuum.Residual.Cubic
