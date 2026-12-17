module

public import TreeLargeSupports

@[expose] public section


/-! A13. Common height, area and full-row inequalities, and the
small-gap exception to the uniform support of slope 0.36. -/

noncomputable section
namespace Colouring.Continuum.Large.Scalar

variable {N D t E e L h : ℝ}

def M (h E : ℝ) := h-(1+h)*(E/h)

namespace Actual
variable (a : Actual N D t E e L)
include a

lemma exceptional (hn : 3.8 ≤ N) (hd : D ≤ 0.40) : 0.36 < t-L := by
  linarith only [a.floor (a.row₃ hn),hn,hd,a.length]

lemma regular (hn : 3.8 ≤ N → 0.40 ≤ D) : Support t D 0.36 := by
  rcases le_total N 3.8 with h|h
  · exact a.row₂ h
  exact a.row₄ h (hn h)

lemma high_t (hn : 3.64 ≤ N) : 0.91 < t := by linarith only [hn,a.left]

lemma lower (hn : N ≤ 3.64) : 0.39 < t-L := by
  linarith only [a.floor (a.row₁ hn),a.start]

lemma height_min : 0.327 < t-L := by
  rcases le_total N 3.64 with h|h
  · linarith only [a.lower h]
  by_cases hn : 3.8 ≤ N → 0.40 ≤ D
  · linarith only [a.floor (a.regular hn),a.high_t h]
  push Not at hn
  linarith only [a.exceptional hn.1 hn.2.le]

lemma hpos : 0 < t-L := sub_pos.mpr a.short

lemma product : 1/16 < (t-L)*D := by
  have hd : 0.2496 < D := by linarith only [a.gap,a.size]
  linarith only [mul_lt_mul_of_pos_left hd a.hpos,a.height_min]

lemma bounds : E/(t-L) < 0.14 ∧ 0.19 < M (t-L) E := by
  have hh : M (t-L) E = t-L-E-E/(t-L) := by
    unfold M
    have hp := a.hpos
    field_simp
    ring
  rw [hh]
  rcases le_total N 3.64 with h|h
  · have h₀ : E/(t-L) < 0.14 :=
      (div_lt_iff₀ a.hpos).mpr (by linarith only [a.lower h,a.area_cap])
    exact ⟨h₀,by linarith only [a.lower h,a.area_cap,h₀]⟩
  have h₀ : E/(t-L) < 0.10 :=
    (div_lt_iff₀ a.hpos).mpr (by linarith only [a.height_min,a.area_cap₃ h])
  constructor <;> linarith only [a.height_min,a.area_cap₃ h,h₀]

lemma full_room : E < (1-D+M (t-L) E)*M (t-L) E := by
  have hm := a.bounds.2
  have h₀ : 0.377 < 1-D+M (t-L) E := by linarith only [hm,a.ratio]
  linarith only [a.area_cap,mul_lt_mul_of_pos_right h₀
    (by linarith only [hm] : 0 < M (t-L) E),hm]

lemma from_square (hh : D/2 < t-L) (hs : G N < (t-L-D/2)^2) :
    D < 2*(t-L) ∧ (t-L)*(D-(t-L)) < S D E e := by
  constructor <;> linarith only [hh,hs,a.s_lower,mul_nonneg a.positive.le a.area]

lemma exceptional_gain (hn : 3.8 ≤ N) (hd : D ≤ 0.40) :
    D < 2*(t-L) ∧ (t-L)*(D-(t-L)) < S D E e := by
  have hh : 0.14 < t-L-D/2 := by linarith only [a.exceptional hn hd,hd]
  apply a.from_square (by linarith only [hh])
  have hg := G_le (by norm_num : (3.64:ℝ) ≤ 3.8) hn
  have he : G 3.8 < 0.14^2 := by norm_num [G]
  exact (hg.trans_lt he).trans (pow_lt_pow_left₀ hh (by norm_num) (by norm_num))

#print axioms full_room
#print axioms exceptional_gain
end Actual
end Colouring.Continuum.Large.Scalar
