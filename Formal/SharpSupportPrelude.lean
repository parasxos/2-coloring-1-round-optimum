module

public import SharpEulerConclusion
public import SharpSupportData

@[expose] public section


/-! W02. The stronger lower bound on spacing and the sharpened
Euler displacement apply after R12, without any support assumption. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual

namespace Cubic.Inputs
variable {N z h e κ:ℝ} {n:ℕ} (a : Inputs N z e κ h n)
include a

lemma short_spacing (hh : h ≤ 0.125) (hz : z ≤ 0.096) : e ≤ 0.8*z := by
  have hn : 7 ≤ n := a.count a.cap (by norm_num; linarith only [hz,hh,a.lo])
  have he := a.e_cap hn
  norm_num at he
  linarith only [he]

lemma short_estimate (hz : z ≤ 0.096) (he : e ≤ 0.8*z) :
    (3.92-N)*z*(1+z)/16 ≤ 4*(Q N z e-Q₀) := by
  rcases le_total 3.92 N with hn|hn
  · have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn)
      (mul_nonneg a.zp.le (add_nonneg zero_le_one a.zp.le))
    linarith only [hh,a.floor]
  have hs := pow_le_pow_left₀ (show 0 ≤ e-z/2 by linarith only [a.e_floor,a.zp])
    (show e-z/2 ≤ 0.0288 by linarith only [he,hz]) 2
  have ht := mul_le_mul hn hs (sq_nonneg _) (by norm_num)
  have hw := mul_le_mul_of_nonneg_left (mul_le_mul hz (add_le_add_right hz 1)
    (add_nonneg zero_le_one a.zp.le) (by norm_num)) (sub_nonneg.mpr hn)
  unfold Q Q₀
  rcases le_total N 3.8 with h|h
  · have hu : (N-3)^2 ≤ 0.8^2 := by
      linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ N-2.2 by linarith only [a.lo])]
    linarith only [mul_le_mul h hu (sq_nonneg _) (by norm_num),ht,hw,a.lo]
  have hu := pow_le_pow_left₀ (show 0 ≤ N-3 by linarith only [h])
    (show N-3 ≤ 0.92 by linarith only [hn]) 2
  linarith only [mul_le_mul hn hu (sq_nonneg _) (by norm_num),ht,hw,h]

set_option maxHeartbeats 600000 in
lemma sharp_shift (β:ℝ) (hh:h ≤ 0.125) (hz:z ≤ 0.096) :
    (h+z)*β*(1+h-β+2*z)+Support.δ z h (β-h-z) ≤ Euler.exactPrice N z h e := by
  have hp : 0 ≤ 4*N-2*h-z-1 := by linarith only [a.lo,hh,hz]
  unfold Support.δ Euler.exactPrice
  dsimp only
  linarith only [a.short_estimate hz (a.short_spacing hh hz),
    a.tangent (by linarith only [hh]),mul_nonneg hp (sq_nonneg (e-3*z/4))]

end Cubic.Inputs

namespace Mark
open ZPlateau Strip Large Arms
variable {f g h : Rule} {e X s m l : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)
include a b c
lemma small_height : height g l/u g ≤ 0.125 :=
  (div_le_iff₀ (upos a.term.sel)).mpr (by linarith only [c.slight])

lemma small_gap : Large.gap g/u g ≤ 0.096 :=
  (div_le_iff₀ (upos a.term.sel)).mpr (narrow a b c).2.le

lemma small_payment : 0.16*(Large.gap g)^2 ≤ bCut f*(Large.gap g-bCut f) := by
  have hu := upos a.term.sel
  have v := cubic_inputs a b c
  have hp := v.charge (v.short_spacing (small_height a b c) (small_gap a b c))
    (show (0.16:ℝ) ≤ 0.8*(1-0.8) by norm_num)
  field_simp at hp
  linarith only [hp]

lemma first_width : height g l+Large.gap g ≤ α g l := c.longer (narrow a b c).1.le

lemma second_width : 2*Large.gap g ≤ β g l := by
  have hu := upos a.term.sel
  have hh := (narrow a b c).1
  have ht := first_width a b c
  have he : height g l*(height g l+Large.gap g)*u g ≤ prod g l :=
    le_trans (by linarith only [c.reward,c.floor]) c.bound
  by_contra! hβ
  have h₁ : 0.096*u g>Large.gap g := (narrow a b c).2
  have h₂ : Large.gap g>0.068*u g := by linarith only [hh,c.right,hβ]
  have hj : 0 < β g l-height g l-Large.gap g := by linarith only [c.right]
  have ha : 0 < u g-β g l-height g l := by linarith only [c.total,c.left]
  have hb : (α g l-height g l)*(u g-α g l-β g l) ≤ 0.796^2*u g^2/4 := by
    have hc := pow_le_pow_left₀ ha.le
      (show u g-β g l-height g l ≤ 0.796*u g by linarith only [c.right,hh,h₂]) 2
    linarith only [hc,sq_nonneg ((α g l-height g l)-(u g-α g l-β g l))]
  have hd := mul_le_mul hb (show β g l-height g l-Large.gap g ≤ 0.028*u g by
    linarith only [hβ,h₁,hh]) hj.le (by positivity)
  have hf := mul_le_mul_of_nonneg_right (mul_le_mul hh.le
    (add_le_add hh.le h₂.le) (by positivity) c.pos.le) hu.le
  unfold prod at he
  linarith only [he,hf,hd,pow_pos hu 3]

#print axioms second_width
#print axioms small_payment
#print axioms Cubic.Inputs.sharp_shift
end Mark
end Colouring.Continuum.Residual
