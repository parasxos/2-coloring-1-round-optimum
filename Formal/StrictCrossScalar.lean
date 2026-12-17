module

public import TreeLargePoly
public import TreeLargeScale

@[expose] public section


/-! R04. A cubic tangent excludes the matching prefix in the entire small-gap range. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.CrossStrip
open ZPlateau Hessian Strip Large
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (c : Prefix f g h l p)


open Scalar
lemma margin_tail {N D : ℝ} (hn : 3.8≤N) (hn' : N≤3.94) (hd : 0≤D) :
    0.195*D^2 < Scalar.P N D := by
  have ha : 0.00138 < Scalar.A N := by
    have hh := P_tangent (b:=3.93) (N:=N) (D:=0) (by linarith only [hn]) (by norm_num) le_rfl
    unfold Scalar.P Scalar.A Scalar.B Scalar.C Scalar.deriv a₀ at *
    linarith only [hh,hn,hn']
  have hc : 0.226 < Scalar.C N := by
    unfold Scalar.C a₀
    linarith only [hn]
  have hu : 0 ≤ a₀*D^3 := by unfold a₀; positivity
  unfold Scalar.P
  linarith only [ha,hu,mul_le_mul_of_nonneg_right hc.le (sq_nonneg D),
    mul_le_mul_of_nonneg_right (B_min N).le hd,sq_nonneg (0.062*D-0.0121)]

lemma margin {N D : ℝ} (hn : 2.38≤N) (hn' : N≤3.94) (hd : 0≤D) (hd' : D≤0.813) :
    0.195*D^2 < Scalar.P N D := by
  rcases le_total N 3.8 with h|h
  · exact (margin_tail le_rfl (by norm_num) hd).trans_le (P_anti hn h le_rfl hd hd')
  exact margin_tail h hn' hd

include a
theorem physical :
    (t g)^2*(u g*t g/3+u g*(q g-t g)/2)+0.195*t g*u g*(q g-t g)^2 <
      t g*Sharp.κ₀*(1-t g)*((1-t g)^2+(t g)^2) := by
  rw [a.q_eq,a.t_eq,a.u_eq]
  have v := a.active.proj.budgets a.active.sel
  have hu := Sharp.product_component v.up (add_pos v.tp v.bpo) (sub_pos.mpr v.bq)
    (by linarith only [v.sum]) (v.kv.trans_le v.charge)
  have he : 1/u f = 1+2*(t f/u f)+(q f-t f)/u f := by
    have hp := v.up
    field_simp
    linarith only [v.sum]
  have hD : 0≤(q f-t f)/u f := div_nonneg (sub_nonneg.mpr a.active.proj.less.le) v.up.le
  have hm := margin ((le_div_iff₀ v.up).mpr (by linarith only [hu.2]) : 2.38 ≤ 1/u f)
    ((div_le_iff₀ v.up).mpr (by linarith only [hu.1])) hD ((div_le_iff₀ v.up).mpr a.trim.2.2.2.1.le)
  rw [← Scalar.proj he,Scalar.F,
    show 1+t f/u f+(q f-t f)/u f=(1-t f)/u f by
      have hp := v.up
      field_simp
      linarith only [v.sum]] at hm
  have ht := v.tp
  have hp := v.up
  have ht' : 0 < 1-t f := by linarith only [a.active.proj.less,a.trim.2.1]
  have hh : t f*0.035366*(1-t f)*((1-t f)^2+(t f)^2) <
      t f*Sharp.κ₀*(1-t f)*((1-t f)^2+(t f)^2) :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left sharper ht) ht')
      (by positivity)
  field_simp at hm
  exact lt_trans (by linarith only [mul_lt_mul_of_pos_left hm ht]) hh

#print axioms physical

end Colouring.Continuum.CrossStrip
