module

public import SharpChildLines

@[expose] public section


/-! W13. The short-arm price comparison by six applications of
the supporting planes. The first and last endpoints overlap. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize
open Colouring.Continuum.Residual.Localize.Child
variable {N z h e κ H i j A B x m : ℝ}
namespace Given
variable (d:Given N z h e κ H i j A B)
include d

lemma budget_b {a:ℝ} (ha:a≤j) : a*B≤credit i j h H z e :=
  (mul_le_mul_of_nonneg_right ha d.gb).trans d.shellB

private lemma price_on {a b:ℝ} (hp:0<a) (hl:a≤j) (hu:j≤b)
    (hw:A+0.534*B+0.12*(1/0.084+1.81/a)*B <
      0.12*(2*(i-z)-j+(0.104*(i-z)+0.197*z+0.144*(H-0.104-0.15*z))/b)) :
    A+0.534*B<0.12*(2*(i-z)-j+((h+z)*i-(j+(h+z))*(B/h))/j) := by
  have he : 0.104*(i-z)+0.197*z+0.144*(H-0.104-0.15*z) ≤ (h+z)*i := by
    have hh := mul_nonneg (show 0≤h+z-0.104 by linarith only [d.tall_mid,d.zp])
      (show 0≤ i-0.144 by linarith only [d.fmin,d.zp])
    linarith only [hh,d.midpoint,d.tall_mid,d.zp]
  have hw' := (div_le_div_of_nonneg_right he (hp.trans_le hl |>.trans_le hu).le).trans
    (div_le_div_of_nonneg_left (mul_pos d.cp d.ip).le d.jp hu)
  have hc : (h+z)/h≤1.81 := (div_le_iff₀ d.hp).mpr (by linarith only [d.high,d.narrow])
  have hs : (j+(h+z))*(B/h)/j ≤ (1/0.084+1.81/a)*B := by
    have hj := d.jp
    have hh := d.hp
    rw [show (j+(h+z))*(B/h)/j = (1/h+(h+z)/h/j)*B by field_simp]
    exact mul_le_mul_of_nonneg_right (add_le_add (one_div_le_one_div_of_le (by norm_num) d.high.le)
      ((div_le_div_of_nonneg_right hc d.jp.le).trans
        (div_le_div_of_nonneg_left (by norm_num) hp hl))) d.gb
  rw [sub_div]
  linarith only [hw,hw',hs]

private lemma short_price_1 (hl:0.25≤j) (hu:j≤0.3) :
    A+0.534*B<0.12*(2*(i-z)-j+((h+z)*i-(j+(h+z))*(B/h))/j) := by
  apply d.price_on (by norm_num : (0:ℝ)<0.25) hl hu
  have ha := d.tangent 0.118 0 (by norm_num)
  have hb := d.tangent 0.12 0 (by norm_num)
  have hh := mul_nonneg (show 0≤ i-0.155 by linarith only [d.left_bound,d.cap]) (sub_nonneg.mpr hu)
  norm_num at ha hb ⊢
  linarith only [ha,hb,hu,d.width_sum,hh,d.budget _ hl,d.budget_b hl,
    d.right_support 0.116 0.3 0.255 (by norm_num) (by norm_num)]

private lemma short_price_2 (hl:0.3≤j) (hu:j≤0.335) :
    A+0.534*B<0.12*(2*(i-z)-j+((h+z)*i-(j+(h+z))*(B/h))/j) := by
  apply d.price_on (by norm_num : (0:ℝ)<0.3) hl hu
  have ha := d.tangent 0.118 0.03 (by norm_num)
  have hb := d.tangent 0.12 0.03 (by norm_num)
  have hh := mul_nonneg (show 0≤ i-0.155 by linarith only [d.left_bound,d.cap]) (sub_nonneg.mpr hu)
  norm_num at ha hb ⊢
  linarith only [ha,hb,hu,hh,d.budget _ hl,d.budget_b hl,
    d.right_support 0.116 0.33 0.245 (by norm_num) (by norm_num),
    d.right_support 0.116 0.34 0.235 (by norm_num) (by norm_num)]

private lemma short_price_3 (hl:0.335≤j) (hu:j≤0.36) :
    A+0.534*B<0.12*(2*(i-z)-j+((h+z)*i-(j+(h+z))*(B/h))/j) := by
  apply d.price_on (by norm_num : (0:ℝ)<0.335) hl hu
  have ha := d.tangent 0.12 0.03 (by norm_num)
  have hb := d.tangent 0.122 0.03 (by norm_num)
  norm_num at ha hb ⊢
  linarith only [ha,hb,hu,d.budget _ hl,d.budget_b hl,
    d.left_support 0.116 0.225 0.36 (by norm_num) (by norm_num),
    d.left_support 0.116 0.235 0.36 (by norm_num) (by norm_num),
    d.right_support 0.116 0.36 0.225 (by norm_num) (by norm_num)]

private lemma short_price_4 (hl:0.36≤j) (hu:j≤0.385) :
    A+0.534*B<0.12*(2*(i-z)-j+((h+z)*i-(j+(h+z))*(B/h))/j) := by
  apply d.price_on (by norm_num : (0:ℝ)<0.36) hl hu
  have ha := d.tangent 0.12 0.03 (by norm_num)
  have hb := d.tangent 0.122 0.03 (by norm_num)
  norm_num at ha hb ⊢
  linarith only [ha,hb,d.budget _ hl,d.budget_b hl,
    d.left_support 0.116 0.215 0.38 (by norm_num) (by norm_num),
    d.left_support 0.112 0.225 0.38 (by norm_num) (by norm_num),
    d.right_support 0.116 0.38 0.215 (by norm_num) (by norm_num),
    d.right_support 0.112 0.38 0.225 (by norm_num) (by norm_num)]

private lemma short_price_5 (hl:0.385≤j) (hu:j≤0.41) :
    A+0.534*B<0.12*(2*(i-z)-j+((h+z)*i-(j+(h+z))*(B/h))/j) := by
  apply d.price_on (by norm_num : (0:ℝ)<0.385) hl hu
  have ha := d.tangent 0.122 0.03 (by norm_num)
  have hb := d.tangent 0.124 0.03 (by norm_num)
  norm_num at ha hb ⊢
  linarith only [ha,hb,d.budget _ hl,d.budget_b hl,
    d.left_support 0.12 0.205 0.39 (by norm_num) (by norm_num),
    d.left_support 0.116 0.215 0.39 (by norm_num) (by norm_num),
    d.right_support 0.116 0.38 0.215 (by norm_num) (by norm_num),
    d.right_support 0.12 0.39 0.205 (by norm_num) (by norm_num)]

private lemma short_price_6 (hl:0.41≤j) (hu:j≤0.46) :
    A+0.534*B<0.12*(2*(i-z)-j+((h+z)*i-(j+(h+z))*(B/h))/j) := by
  apply d.price_on (by norm_num : (0:ℝ)<0.41) hl hu
  have ha := d.tangent 0.12 0.03 (by norm_num)
  have hn : 0≤credit i j h H z e := (mul_nonneg d.ip.le d.ga).trans d.shellA
  norm_num at ha ⊢
  linarith only [ha,hl,d.ga,hn,d.budget _ hl,
    d.left_support 0.112 0.215 0.41 (by norm_num) (by norm_num),
    d.right_support 0.116 0.41 0.205 (by norm_num) (by norm_num),
    d.right_support 0.112 0.41 0.215 (by norm_num) (by norm_num)]

lemma short_price (hj:0.25≤j) :
    A+0.534*B<0.12*(2*(i-z)-j+((h+z)*i-(j+(h+z))*(B/h))/j) := by
  rcases le_total j 0.3 with hu|hl
  · exact d.short_price_1 hj hu
  rcases le_total j 0.335 with hu|hl
  · exact d.short_price_2 hl hu
  rcases le_total j 0.36 with hu|hl
  · exact d.short_price_3 hl hu
  rcases le_total j 0.385 with hu|hl
  · exact d.short_price_4 hl hu
  rcases le_total j 0.41 with hu|hl
  · exact d.short_price_5 hl hu
  exact d.short_price_6 hl (by linarith only [d.jcap])

#print axioms short_price
end Given
end Colouring.Continuum.Residual.Localize
