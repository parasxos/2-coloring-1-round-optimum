module

public import TreeFlatBase

@[expose] public section


/-! A16. Keep the true strip width in the last two lines of the
deletion inequality. A single square is the only negative term after
moving the remaining charge to the product D(D-b). -/

noncomputable section
namespace Colouring.Continuum.OneFlat.PrefixBound

def extra (D l b : ℝ) := C l*(b-D/2)^2+b/l*(D/2-2*b/3)
def slope (t l b : ℝ) := C l*(t+b)-1/2-b/(2*l)

variable {D t l b E : ℝ}

private lemma c_mul {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 0.25)
    (hl : r ≤ l) (hu : l ≤ 0.373) : C r*r ≤ C l*l := by
  have hh : 0 ≤ 3-4*(l+r)+2*(l^2+l*r+r^2) := by
    linarith only [hu,hr',sq_nonneg l,sq_nonneg r,mul_nonneg (hr.trans hl) hr]
  unfold C
  linarith only [mul_nonneg (sub_nonneg.mpr hl) hh]

private lemma c_anti (hl : l ≤ t) (ht : t ≤ 0.373) : C t ≤ C l := by
  unfold C
  linarith only [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 4-2*(l+t) by linarith only [hl,ht])]

private lemma square (hl : 0<l) :
    extra D l b = (C l-2/(3*l))*(b-D/2)^2+1/(6*l)*(D*(D-b)) := by
  rw [extra]
  field_simp
  ring

theorem small_error (ht : 0.25≤t) (ht' : t≤0.373)
    (hl : 0.165≤l) (hl' : l≤t) (hb : 0≤b) (hE : 0≤E) (he : b+E≤D) (hd : D≤0.08) :
    -0.004 ≤ extra D l b + E*slope t l b := by
  have hu := hl'.trans ht'
  have hp : 0<l := by linarith only [hl]
  have hi := c_mul (by norm_num) (by norm_num) hl hu
  norm_num [C] at hi
  have h₀ : -1.8 ≤ C l-2/(3*l) := by
    rw [le_sub_comm,div_le_iff₀ (by positivity)]
    unfold C
    linarith only [hi,hl]
  have h₁ : -0.7 ≤ C l-1/(2*l) := by
    rw [le_sub_comm,div_le_iff₀ (by positivity)]
    unfold C
    linarith only [hi,hl]
  have hc : 1/2 ≤ C l*t := by
    have hh := c_mul (by norm_num) le_rfl ht ht'
    norm_num [C] at hh
    have ht₀ := mul_le_mul_of_nonneg_right (c_anti hl' ht') (show 0≤t by linarith only [ht])
    unfold C at *
    linarith only [hh,ht₀]
  have hs : -0.7*b ≤ slope t l b := by
    rw [slope,show b/(2*l)=1/(2*l)*b by ring]
    linarith only [hc,mul_le_mul_of_nonneg_right h₁ hb]
  have hbd : 0 ≤ D-b := by linarith only [he,hE]
  have hD : 0 ≤ D := by linarith only [he,hE,hb]
  have he' : b*E ≤ D^2/4 := by
    linarith only [sq_nonneg (b-E),pow_le_pow_left₀ (add_nonneg hb hE) he 2]
  have hsq : (b-D/2)^2 ≤ D^2/4 := by linarith only [mul_nonneg hb hbd]
  rw [square hp]
  linarith only [mul_le_mul_of_nonneg_right h₀ (sq_nonneg (b-D/2)),
    mul_nonneg (show 0≤1/(6*l) by positivity) (mul_nonneg hD hbd),
    hsq,mul_le_mul_of_nonneg_left hs hE,he',pow_le_pow_left₀ hD hd 2]

theorem large_error (ht : 0.31≤t) (ht' : t≤0.373)
    (hl : 0.23≤l) (hl' : l≤t) (hb : 0≤b) (hE : 0≤E)
    (he : b+E≤D) (hd : D≤0.08) (hm : D-2*b≤E) :
    0 < 0.49*(0.3612-(0.3683-0.132*b-0.12*(0.08-D))) +
      (extra D l b + E*slope t l b) := by
  have hu := hl'.trans ht'
  have hp : 0<l := by linarith only [hl]
  have hi := c_mul (by norm_num) (by norm_num) hl hu
  norm_num [C] at hi
  have h₀ : -0.8 ≤ C l-2/(3*l) := by
    rw [le_sub_comm,div_le_iff₀ (by positivity)]
    unfold C
    linarith only [hi,hl]
  have h₁ : 0 ≤ C l-1/(2*l) := by
    rw [le_sub_comm,div_le_iff₀ (by positivity)]
    unfold C
    linarith only [hi]
  have h₂ : 0.44 ≤ 1/(6*l) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hu]
  have h₃ : 1.78 ≤ C l := by
    have ha := c_anti hu le_rfl
    norm_num [C] at ha
    unfold C
    linarith only [ha]
  have hs : 0.04 ≤ slope t l b := by
    rw [slope,show b/(2*l)=1/(2*l)*b by ring]
    linarith only [mul_nonneg h₁ hb,mul_le_mul h₃ ht (by norm_num) (by linarith only [h₃])]
  have hbd : 0 ≤ D-b := by linarith only [he,hE]
  have hD : 0 ≤ D := by linarith only [he,hE,hb]
  have hlow : -0.8*(b-D/2)^2+0.44*(D*(D-b))+E*0.04 ≤ extra D l b + E*slope t l b := by
    rw [square hp]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₀ (sq_nonneg _))
      (mul_le_mul_of_nonneg_right h₂ (mul_nonneg hD hbd))) (mul_le_mul_of_nonneg_left hs hE)
  rcases le_total b (D/2) with h|h
  · linarith only [hlow,mul_nonneg hb (sub_nonneg.mpr h),mul_nonneg hD (sub_nonneg.mpr h),
      h,hm,hd,sq_nonneg (D-0.06)]
  have he₁ := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr h)
  have he₂ := mul_nonneg hbd (sub_nonneg.mpr h)
  linarith only [hlow,hE,he₁,he₂,hbd,hd,sq_nonneg (D-0.06)]

#print axioms small_error
#print axioms large_error
end Colouring.Continuum.OneFlat.PrefixBound
