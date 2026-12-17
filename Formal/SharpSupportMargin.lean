module

public import SharpSupportPrice

@[expose] public section


/-! W02. The discriminants rule out either short arm. The product
estimate gives strict separation once the two trace costs are joined. -/
noncomputable section
namespace Colouring.Continuum.Residual.Support
def U (z h i j:ℝ) := m z h j-i+2*h

variable {z h i j:ℝ}
namespace Valid
variable (a:Valid z h i j) (d:First z h i j)

include a
lemma gp : 0 ≤ G z h i j := div_nonneg a.Apos a.jp.le

lemma pp : 0 < P z h j := by
  have hh := a.hpos
  have hz := a.zp
  exact div_pos (by unfold C Euler.C;positivity) a.jp

lemma ja : j*G z h i j=A z h i j := mul_div_cancel₀ _ a.jp.ne'

lemma ig : i*G z h i j=i*(m z h j-i)-P z h j := by
  have hp := a.ip
  have hj := a.jp
  unfold G A Euler.W m P C
  field_simp
  ring

lemma ib : i*G z h i j ≤ B z h j := by
  rw [a.ig]
  exact le_trans (by linarith only [sq_nonneg (m z h j-2*i)]) (le_max_left ..)

lemma ug : G z h i j+2*h < U z h i j := by
  have hh : G z h i j < m z h j-i :=
    lt_of_mul_lt_mul_left (by linarith only [a.ig,a.pp]) a.ip.le
  exact add_lt_add_left hh _

lemma up : 0 < U z h i j :=
  lt_trans (add_pos_of_nonneg_of_pos a.gp (mul_pos (by norm_num) a.hpos)) a.ug

include d
lemma margin : z*G z h i j < h*(i-z) := by
  have ht := d.disc
  have he : (z*(m z h j+h))^2 < 4*(h+z)*(z*P z h j) := by
    have hj := a.jp
    unfold P
    field_simp
    unfold m
    unfold b at ht
    linarith only [mul_lt_mul_of_pos_left ht a.zp]
  have hw : 0 < (h+z)*i^2-z*(m z h j+h)*i+z*P z h j := by
    have hm : 0 < z*(m z h j+h) := mul_pos a.zp (by
      unfold m;linarith only [a.total,a.ip,a.hpos])
    apply Euler.discriminate (add_pos a.hpos a.zp) a.ip
    rwa [max_eq_left hm.le]
  apply lt_of_mul_lt_mul_left _ a.ip.le
  linarith only [hw,congrArg (z*·) a.ig]

lemma long : z < i := sub_pos.mp (pos_of_mul_pos_right
  ((mul_nonneg a.zp.le a.gp).trans_lt (a.margin d)) a.hpos.le)

lemma gap : z^2 < P z h j := by
  have hh := d.sep
  have hc := (mul_nonneg (le_max_right ..) a.Apos).trans_lt hh
  exact sub_pos.mp (pos_of_mul_pos_right hc
    (mul_nonneg (mul_nonneg (by norm_num) a.hpos.le) a.jp.le))

lemma separated :
    2*G z h i j/(2-G z h i j/U z h i j) < m z h j-i-z^2/i := by
  let G₀ := G z h i j
  let p := P z h j-z^2
  let v := U z h i j
  have hp : 0<p := sub_pos.mpr (a.gap d)
  have he : (i*G₀-p)*G₀ < 4*h*p := by
    apply lt_of_mul_lt_mul_left _ a.jp.le
    have hl := (mul_le_mul_of_nonneg_right
      (le_trans (show i*G₀-p ≤ B z h j+z^2-P z h j by
        dsimp only [p,G₀];linarith only [a.ib]) (le_max_left _ _)) a.Apos).trans_lt d.sep
    rw [←a.ja] at hl
    unfold G₀ p
    unfold G₀ p at hl
    linarith only [hl]
  have hv : 0<v := a.up
  have hi := a.ip
  have hu : G₀+2*h < v := a.ug
  have hc : 0<2-G₀/v := sub_pos.mpr ((div_lt_iff₀ hv).mpr
    (by linarith only [a.hpos,hu,hv]))
  have h₀ : m z h j-i-z^2/i=G₀+p/i := by
    apply mul_left_cancel₀ hi.ne'
    unfold G₀ p
    rw [mul_sub,mul_div_cancel₀ _ hi.ne',mul_add,mul_div_cancel₀ _ hi.ne']
    linarith only [a.ig]
  rw [h₀]
  change 2*G₀/(2-G₀/v)<_
  rw [div_lt_iff₀ hc]
  field_simp
  linarith only [he,mul_lt_mul_of_pos_right hu hp]

#print axioms margin
#print axioms separated
end Valid
end Colouring.Continuum.Residual.Support
