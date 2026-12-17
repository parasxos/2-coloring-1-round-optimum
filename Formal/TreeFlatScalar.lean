module

public import TreeFlatExtra

@[expose] public section


/-! A16. The active pair inequality bounds the midpoint as an affine
function of both the gap and the actual width. This keeps the two
deletion terms correlated and avoids enumeration of prefix counts. -/

noncomputable section
namespace Colouring.Continuum.OneFlat.PrefixBound

variable {q t D w l b E Y : ℝ}

lemma at_right (hqt : t ≤ q) (hq : 2*q ≤ 1) (hl : 0 ≤ l) (hl' : l≤t) (hb : 0≤b)
    (hy : t < Y) (hy' : Y ≤ 1-q)
    (he : l*Y-l^2/2+l*b/2 ≤ q*(Y-t)+max (Y-q) 0 ^2/4) :
    l*(1-q)-l^2/2+l*b/2+q*t ≤ 1/4 := by
  have hp : 0 ≤ 1-q-t := by linarith only [hy,hy']
  have hu : max (Y-q) 0 ≤ 1-2*q := max_le (by linarith only [hy']) (by linarith only [hq])
  have hv : (1-q-t)*max (Y-q) 0 ≤ (Y-t)*(1-2*q) := by
    rcases le_total Y q with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),mul_zero]
      exact mul_nonneg (sub_nonneg.mpr hy.le) (by linarith only [hq])
    rw [max_eq_left (sub_nonneg.mpr h)]
    linarith only [mul_nonneg (sub_nonneg.mpr hqt) (sub_nonneg.mpr hy')]
  have hz : (1-q-t)*max (Y-q) 0 ^2 ≤ (Y-t)*(1-2*q)^2 := by
    linarith only [mul_le_mul hv hu (le_max_right _ _)
      (mul_nonneg (sub_nonneg.mpr hy.le) (sub_nonneg.mpr hq))]
  have hh : 0 ≤ l*t-l^2/2+l*b/2 := by
    linarith only [mul_nonneg hl (sub_nonneg.mpr hl'),sq_nonneg l,mul_nonneg hl hb]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hy)
  linarith only [mul_nonneg (sub_nonneg.mpr hy') hh,mul_le_mul_of_nonneg_left he hp,hz]

lemma affine (hw : w=(q+t)/2) (hd : D=q-t) (hw₀ : 0.35≤w) (hw₁ : w≤0.373)
    (hd₀ : 0≤D) (hd₁ : D≤0.08) (hl : w-0.12≤l) (hl' : l≤t) (hb : 0≤b)
    (he : l*(1-q)-l^2/2+l*b/2+q*t ≤ 1/4) :
    w ≤ 0.3683-0.132*b-0.12*(0.08-D) := by
  have hl₀ : 0 ≤ 1-q-(l+(w-0.12))/2+b/2 := by linarith only [hw,hw₁,hl,hl',hb]
  have hmid : (w-0.12)*(1-q)-(w-0.12)^2/2+(w-0.12)*b/2+q*t ≤ 1/4 := by
    linarith only [he,mul_nonneg (sub_nonneg.mpr hl) hl₀]
  rw [show t=w-D/2 by linarith only [hw,hd],show q=w+D/2 by linarith only [hw,hd]] at hmid
  have hq : 0.102 ≤ (w-0.12)/2+(D+0.08)/4 := by linarith only [hw₀,hd₀]
  linarith only [hmid,mul_nonneg (sub_nonneg.mpr hd₁) (sub_nonneg.mpr hq),
    mul_nonneg hb (show 0≤(w-0.12)/2-0.85*0.132 by linarith only [hw₀]),
    mul_nonneg (sub_nonneg.mpr hw₀) (sub_nonneg.mpr hw₁),hw₁]

theorem excluded (hw : w=(q+t)/2) (hd : D=q-t) (hw₀ : 0.29≤w) (hw₁ : w≤0.373)
    (hd₁ : D≤0.08) (hl : t-max D ((1-q-t)/8+2*D/5)≤l) (hl' : l≤t)
    (hb : 0≤b) (hE : 0≤E) (he : b+E≤D) (hm : D-2*b≤E)
    (hd' : base w l + extra D l b + E*slope t l b ≤ 0)
    (hy : t < Y) (hy' : Y ≤ 1-q)
    (hp : l*Y-l^2/2+l*b/2 ≤ q*(Y-t)+max (Y-q) 0 ^2/4) :
    False := by
  have hqt : t≤q := by linarith only [hd,hb,hE,he]
  have ht : 0.25 ≤ t := by linarith only [hw,hd,hw₀,hd₁]
  have hu : t ≤ w := by linarith only [hw,hqt]
  have hmax : max D ((1-q-t)/8+2*D/5) ≤ 0.085 :=
    max_le (by linarith only [hd₁]) (by linarith only [hw,hw₀,hd₁])
  have hl₀ : 0.165≤l := by linarith only [hl,hmax,ht]
  rcases le_total w 0.35 with h|h
  · have hh := small_base hw₀ h (show w-0.125≤l by linarith only [hw,hd,hl,hmax,hd₁]) (hl'.trans hu)
    have hh' := small_error ht (hu.trans hw₁) hl₀ hl' hb hE he hd₁
    linarith only [hh,hh',hd']
  have hmax' : max D ((1-q-t)/8+2*D/5) ≤ 0.08 :=
    max_le hd₁ (by linarith only [hw,h,hd₁])
  have hl₁ : w-0.12≤l := by linarith only [hw,hd,hl,hmax',hd₁]
  have ha := at_right hqt (by linarith only [hw,hd,hw₁,hd₁])
    (by linarith only [hl₀]) hl' hb hy hy' hp
  have ha' := affine hw hd h hw₁ (by linarith only [hd,hqt]) hd₁ hl₁ hl' hb ha
  have hh := large_base h hw₁ hl₁ (hl'.trans hu)
  have hh' := large_error (by linarith only [hw,hd,hd₁,h]) (hu.trans hw₁)
    (by linarith only [hl₁,h]) hl' hb hE he hd₁ hm
  linarith only [hh,hh',hd',ha']

#print axioms excluded
end Colouring.Continuum.OneFlat.PrefixBound
