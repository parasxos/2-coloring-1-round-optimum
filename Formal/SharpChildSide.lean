module

public import SharpChildPlanes

@[expose] public section


/-! W10. Sort only the cuts, retaining the orientation of the band
payment in the upper estimates. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Child
variable {z c f j A B P Q:ℝ}

abbrev kw (z j:ℝ) := 1-z-2*j
abbrev K (z f j:ℝ) := 1-z-f-j
abbrev S (z j:ℝ) := 1-z-j

structure Side (z c f j A B P Q:ℝ) : Prop where
  zp : 0<z
  small : z<0.068
  cp : 0<c
  cap : c<0.161
  hmin : 0.10395<c-z/2
  fmin : 0.144<f
  jmin : 0.225<j
  fmax : f+c<0.48
  jmax : j+c<0.56
  order : f≤j
  diff : j-f<0.23
  kmin : 0.29<K z f j
  ga : 0≤A
  gb : 0≤B
  area : A+B<0.013
  pc : P≤f+c+0.022/f
  qc : Q≤j+c+0.022/j
  qmax : Q≤0.56+0.011/j
  large : 0.1<j-f → Q≤j+c+0.011/j
  low : 0.1<j-f → f≤0.176 → A+B<0.00635
  high : 0.106≤j-f → (f+z)*(A+B) < 0.01462-0.03307*j+0.00511*z

namespace Side
variable (d:Side z c f j A B P Q)
include d
lemma fp : 0<f := by linarith only [d.fmin]
lemma jp : 0<j := by linarith only [d.jmin]
lemma lower : 0.0879<kw z j := by unfold kw;linarith only [d.jmax,d.hmin]
lemma lower' : 0.932-2*j<kw z j := by unfold kw;linarith only [d.small]
lemma pos : 0<kw z j := by linarith only [d.lower]

lemma minimum : 0.014<kw z j*f := by
  rcases le_total j 0.39 with h|h
  · have hh : 0.152<kw z j := by linarith only [d.lower',h]
    linarith only [mul_le_mul hh.le d.fmin.le (by norm_num) d.pos.le]
  have hh : 0.16<f := by linarith only [h,d.diff]
  linarith only [mul_le_mul d.lower.le hh.le (by norm_num) d.pos.le]

lemma errors : A/j+B/f<kw z j := by
  refine lt_of_le_of_lt (add_le_add_left (div_le_div_of_nonneg_left d.ga d.fp d.order) _) ?_
  rw [←add_div,div_lt_iff₀ d.fp]
  exact d.area.trans ((by norm_num : (0.013:ℝ)<0.014).trans d.minimum)

lemma psmall : P<S z j := by
  refine lt_of_le_of_lt d.pc ?_
  rw [←lt_sub_iff_add_lt',div_lt_iff₀ d.fp]
  rcases le_total 0.176 f with h|h
  · have hh := mul_le_mul_of_nonneg_right
      (show 0.129≤K z f j-c by linarith only [d.kmin,d.cap]) d.fp.le
    unfold K at hh;unfold S
    linarith only [hh,h]
  have hh := mul_le_mul_of_nonneg_right
    (show 0.189≤K z f j-c by unfold K;linarith only [h,d.diff,d.small,d.cap]) d.fp.le
  unfold K at hh;unfold S
  linarith only [hh,d.fmin]

#print axioms psmall
#print axioms errors
end Side
end Colouring.Continuum.Residual.Localize.Child
