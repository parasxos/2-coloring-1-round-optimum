module

public import StrictCutCompare
public import ActiveStrong

@[expose] public section


/-! E06 and P02. Sharp comparison on the final three cut rows.
The two charges are upper bounds for separate terms. The common
child loss is subtracted just once, by completing one square. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Intermediate
open ZPlateau Removal
variable {f : Rule} {k : ℝ} {w : I}

lemma Budget.near (a : Budget f k) (c : Crossing f w) (hw : t f < (w:ℝ)) (ht : 0.365 ≤ t f) :
    (w:ℝ)-t f < 0.005 ∧ area (flipOuter f) ≤ 0.0069 ∧ volume.real (traceStrip f w) ≤ 0.009 := by
  have hd : q f-t f < 0.005 := by linarith only [a.range.small,a.binary.bounds.2,ht]
  have hq : (w:ℝ) ≤ q f := c.hi
  have hz : (w:ℝ)-t f < 0.005 := by linarith
  have hu : u f ≤ 0.378 := by unfold u; linarith
  have he : (q f-w)/u f ≤ 0.02 :=
    (div_le_iff₀ (upos a.sel)).mpr (by linarith only [a.range.room,hd,hw])
  refine ⟨hz,?_,?_⟩
  · have hm := mul_le_mul_of_nonneg_left he a.Tpos
    linarith only [a.midB c hw,hm,a.total,a.Wpos]
  · have hm := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hw.le)
    have hn := mul_le_mul_of_nonneg_right
      (show (w:ℝ)+((w:ℝ)-t f) ≤ 0.378 by linarith only [a.w_lt c,hz]) (sub_nonneg.mpr hq)
    linarith only [a.midA c,hm,hn,hd,a.total,a.Tpos]

private lemma price {t w B : ℝ} (ht : 0.365 ≤ t) (hw : t ≤ w) (hu : w ≤ 0.373)
    (hb : 0 ≤ B) (hb' : B ≤ 0.0069) :
    max (1-w-t-t) (-(0.28^2)/(2*(t+B/(1-w-t)))) ≤ -0.095 := by
  have hl : 0.254 ≤ 1-w-t := by linarith
  have e : B/(1-w-t) ≤ 0.028 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have he : 0 < 2*(t+B/(1-w-t)) :=
    mul_pos (by norm_num) (add_pos_of_pos_of_nonneg (by linarith) (div_nonneg hb (by linarith)))
  exact max_le (by linarith) ((div_le_iff₀ he).mpr (by linarith))

private lemma triangle_root {t w L : ℝ} (ht : 0.365 ≤ t) (hw : t ≤ w) (hu : w ≤ 0.373)
    (hl : 0 ≤ L) :
    Real.sqrt (0.28*L/((1-2*w)*(1-((1-2*w)+0.04)/(1-w-0.28)))) ≤ 11*t*Real.sqrt L := by
  have he : ((1-2*w)+0.04)/(1-w-0.28) ≤ 0.9 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hc : 0.02 ≤ (1-2*w)*(1-((1-2*w)+0.04)/(1-w-0.28)) := by
    linarith only [mul_le_mul (show 0.254 ≤ 1-2*w by linarith)
      (show 0.1 ≤ 1-((1-2*w)+0.04)/(1-w-0.28) by linarith) (by norm_num)
      (show 0 ≤ 1-2*w by linarith)]
  have tp : 0 < t := by linarith
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt hl,div_le_iff₀ (by linarith)]
  have h := mul_le_mul (pow_le_pow_left₀ (by norm_num) (show 4 ≤ 11*t by linarith) 2)
    hc (by norm_num) (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right h hl,hl]

private lemma triangle_cost {t w L A : ℝ} (ht : 0.365 ≤ t) (hw : t ≤ w) (hu : w ≤ 0.373)
    (hz : w-t ≤ 0.005) (hl : 0 ≤ L) (ha : 0 ≤ A) (ha' : A ≤ 0.009) :
    (w-t)*((A*Real.sqrt (0.28*L/((1-2*w)*(1-((1-2*w)+0.04)/(1-w-0.28)))) +
      max w (A/(1-w-0.28))/0.04*L)/t) ≤ 11*(w-t)*A*Real.sqrt L+0.25*L := by
  have he : A/(1-w-0.28) ≤ w := by
    rw [div_le_iff₀ (by linarith)]
    linarith only [ha',mul_le_mul (ht.trans hw) (show 0.347 ≤ 1-w-0.28 by linarith)
      (by norm_num) (show 0 ≤ w by linarith)]
  rw [max_eq_left he,← mul_div_assoc,div_le_iff₀ (by linarith)]
  have h₁ := mul_le_mul_of_nonneg_left (triangle_root ht hw hu hl)
    (mul_nonneg (sub_nonneg.mpr hw) ha)
  rw [show w/0.04 = 25*w by ring]
  have h₂ : (w-t)*w*25 ≤ 0.25*t := by
    linarith only [ht,mul_le_mul hz hu (by linarith) (by norm_num)]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hl]

theorem Budget.strong (a : Budget f k) (c : Crossing f w) (hw : t f < (w:ℝ))
    (ht : 0.365 ≤ t f) :
    let z := (w:ℝ)-t f
    let A := volume.real (traceStrip f w)
    directed k w ≤ C₀ f w+z*A*area (flipOuter f)/(1-(w:ℝ)-t f) -
      0.095*(u f-T₀ f/t f)*z^2 + (1.25*z^2+11*z*A)^2/3 := by
  intro z A
  obtain ⟨hz,hb,ha⟩ := a.near c hw ht
  have hp := price ht hw.le (a.w_lt c).le a.Bpos hb
  have hA : 0 ≤ A := measureReal_nonneg
  have hc := triangle_cost ht hw.le (a.w_lt c).le hz.le (a.Lpos c) hA ha
  have hi := a.intermediate c hw
  have hs := Intermediate.strong a.sel ht c.lo (a.w_lt c).le
  have he := sq_nonneg ((1.25*z^2+11*z*A)-1.5*Real.sqrt (L₀ f w))
  rw [sub_sq,mul_pow,Real.sq_sqrt (a.Lpos c)] at he
  have hz' : 0 ≤ z := sub_nonneg.mpr hw.le
  have h₁ := mul_le_mul_of_nonneg_left hp (mul_nonneg hz' hA)
  have h₂ := mul_le_mul_of_nonneg_left (a.midA_lower c hw) hz'
  dsimp only at hs hi
  have h₃ := mul_le_mul_of_nonneg_left hs hz'
  rw [mul_add,← mul_assoc z, mul_add] at h₃
  rw [← mul_div_assoc] at h₃
  unfold z A L₀ at *
  linarith only [hi,h₃,hc,h₁,h₂,he]

#print axioms Budget.strong
end Colouring.Continuum.Intermediate
