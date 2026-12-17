module

public import SharpChildSide

@[expose] public section


/-! W10. Multiply the shell comparison retaining the two charges
separately. The transposed upper test pays for part of the linear term. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Child
variable {z c f j A B P Q:ℝ}

structure Duple (z f j A B P Q e l:ℝ) : Prop where
  ep : 0<e
  lp : 0<l
  pc : f+e≤P
  qc : j+l≤Q
  upper : l*(j+l+e-K z f j)≤A
  price : kw z j ≤ ((S z j-(j+l))*e+B)/(f+e)+((S z j-(f+e))*l+A)/(j+l)

def lambda (z j f:ℝ) := f*(j-f)/(f+kw z j)
def mark (v f:ℝ) := v*f^2/(f+v)

namespace Side
variable {e l:ℝ} (d:Side z c f j A B P Q) (w:Duple z f j A B P Q e l)
include d w
lemma reach : l < kw z j := by
  by_contra! h
  have hw := w.upper
  have hh : l*(f-kw z j+l)≤A := by
    have hu := mul_nonneg w.lp.le w.ep.le
    unfold K at hw
    unfold kw
    linarith only [hw,hu]
  linarith only [d.minimum,d.area,d.gb,hh,mul_le_mul_of_nonneg_right h d.fp.le,
    mul_nonneg w.lp.le (sub_nonneg.mpr h)]

lemma multiplied {x:ℝ} (hx:0≤x) (ht:K z f j-f-j≤x) :
    kw z j*f*j ≤ l*f*(j-f)+x^3/27+P*A+Q*B := by
  have he := add_pos d.fp w.ep
  have hl := add_pos d.jp w.lp
  have h₀ := w.price
  rw [div_add_div _ _ he.ne' hl.ne',le_div_iff₀ (mul_pos he hl)] at h₀
  let r := K z f j-f-j-e-l
  have hc : e*l*r≤x^3/27 := by
    rcases le_total r 0 with h|h
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg w.ep.le w.lp.le) h)
        (by positivity)
    have hw := pow_le_pow_left₀ (add_nonneg (add_nonneg w.ep.le w.lp.le) h)
      (show e+l+r≤x by unfold r;linarith only [ht]) 3
    linarith only [hw,mul_nonneg (sq_nonneg (e-l)) h,mul_nonneg
      (sq_nonneg (e+l-2*r)) (show 0≤4*e+4*l+r by linarith only [w.ep,w.lp,h])]
  unfold r K at hc
  unfold S kw at h₀;unfold kw
  linarith only [hc,h₀,mul_le_mul_of_nonneg_right w.pc d.ga,mul_le_mul_of_nonneg_right w.qc d.gb]

lemma simple {x M:ℝ} (hx:0≤x) (ht:K z f j-f-j≤x) (hp:P≤M) (hq:Q≤M) :
    kw z j*f^2 ≤ x^3/27+M*(A+B) := by
  linarith only [d.multiplied w hx ht,mul_le_mul_of_nonneg_right hp d.ga,
    mul_le_mul_of_nonneg_right hq d.gb,mul_nonneg (sub_nonneg.mpr (d.reach w).le)
      (mul_nonneg d.fp.le (sub_nonneg.mpr d.order))]

lemma strong {x M:ℝ} (hx:0≤x) (ht:K z f j-f-j≤x)
    (hp:P+lambda z j f≤M) (hq:Q≤M) :
    (j+kw z j)*mark (kw z j) f ≤ x^3/27+M*(A+B) := by
  have hl := d.reach w
  have hh : lambda z j f*(kw z j*f-A) ≤ (kw z j-l)*f*(j-f) := by
    unfold lambda
    rw [div_mul_eq_mul_div,div_le_iff₀ (add_pos d.fp d.pos)]
    have ht' : kw z j*f-A≤(kw z j-l)*(f+kw z j) := by
      have hw := w.upper
      unfold K at hw
      have hu := mul_nonneg w.lp.le w.ep.le
      unfold kw
      linarith only [hw,hu,sq_nonneg (1-z-2*j-l)]
    linarith only [mul_le_mul_of_nonneg_left ht' (mul_nonneg d.fp.le (sub_nonneg.mpr d.order))]
  have he : (j+kw z j)*mark (kw z j) f=kw z j*f^2+lambda z j f*(kw z j*f) := by
    have ho := add_pos d.fp d.pos
    unfold mark lambda
    generalize kw z j=k at ho ⊢
    field_simp
    ring
  linarith only [d.multiplied w hx ht,hh,he,mul_le_mul_of_nonneg_right hp d.ga,
    mul_le_mul_of_nonneg_right hq d.gb]

#print axioms simple
#print axioms strong
end Side
end Colouring.Continuum.Residual.Localize.Child
