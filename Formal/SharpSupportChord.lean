module

public import SharpSupportExtension

@[expose] public section


/-! W04. The interval tests locate the omitted arm and support an
affine minorant of its rational margin. -/
noncomputable section
namespace Colouring.Continuum.Residual.Support

variable {z h i j:ℝ}

private lemma rational_line {l x r:ℝ} (hh:0<h) (hz:0<z) (hl:0<l)
    (hx:l<x) (hr:x<r) :
    h^2*(l-z)/den z h l +
      h^2*z*(2*h+z)/(den z h l*den z h r)*(x-l) ≤ h^2*(x-z)/den z h x := by
  have hp := hl.trans hx
  have hq := hp.trans hr
  have hm : 0<den z h l := by unfold den;positivity
  have hn : 0<den z h r := by unfold den;positivity
  have ho : 0<den z h x := by unfold den;positivity
  field_simp
  have he := mul_nonneg (mul_nonneg (mul_nonneg
    hz.le (show 0≤2*h+z by positivity)) (add_nonneg hh.le hz.le))
    (mul_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr hr.le))
  unfold den
  linarith only [he]

namespace Valid
variable (a:Valid z h i j) (d:Last z h i j)
include a d
lemma range : 0.18-h < i ∧ i < 0.48-h := by
  have he : P z h j ≤ i*(m z h j-i) := by
    linarith only [a.ig,mul_nonneg a.ip.le a.gp]
  constructor
  · by_contra! h₁
    have hh := mul_nonneg (sub_nonneg.mpr h₁)
      (show 0≤ m z h j-(0.18-h)-i from by linarith only [d.left,h₁])
    linarith only [he,d.start,hh]
  by_contra! h₂
  have hh := mul_nonneg (sub_nonneg.mpr h₂)
    (show 0≤ i+(0.48-h)-m z h j from by linarith only [d.right,h₂])
  linarith only [he,d.stop,hh]

lemma rational : G z h i j < h^2*(i-z)/den z h i := by
  obtain ⟨hl,hr⟩ := a.range d
  have hp : 0<0.18-h := by linarith only [a.hcap]
  have hs : 0<slope z h := by
    have hh := a.hpos
    have hz := a.zp
    have hu := hp.trans (hl.trans hr)
    unfold slope den
    positivity
  have hd : 0 < (1+slope z h)*i^2-(m z h j-intercept z h)*i+P z h j :=
    Euler.discriminate (add_pos one_pos hs) a.ip d.chord
  have he : G z h i j < intercept z h+slope z h*i :=
    lt_of_mul_lt_mul_left (by linarith only [hd,a.ig]) a.ip.le
  refine he.trans_le ?_
  have hw := rational_line a.hpos a.zp hp hl hr
  unfold intercept slope
  linarith only [hw]

lemma first_margin :
    i*G z h i j*(z+i*(h+z)/h)<h*i*(i-z) := by
  have hh := a.hpos
  have hi := a.ip
  have hz := a.zp
  have hd : 0 < den z h i := by unfold den;positivity
  have he := (lt_div_iff₀ hd).mp (a.rational d)
  unfold den at he
  field_simp
  linarith only [he]

lemma second_margin (f:First z h i j) :
    h+i+i*G z h i j/(i-z)<1+2*h-(h+z) := by
  have hu : 0<1-m z h j := by unfold m;linarith only [a.hpos,a.jp,a.zp]
  rw [←lt_sub_iff_add_lt',div_lt_iff₀ (sub_pos.mpr (a.long f))]
  linarith only [a.ig,mul_lt_mul_of_pos_right (a.range d).1 hu,d.strict]

#print axioms first_margin
#print axioms second_margin
end Valid
end Colouring.Continuum.Residual.Support
