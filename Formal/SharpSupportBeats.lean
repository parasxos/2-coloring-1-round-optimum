module

public import SharpSupportData
public import SharpSupportBox
public import SharpEulerSound

@[expose] public section


/-! W02 and W04. Convert the discriminant test into a strict
inequality against the full range of the omitted horizontal cut. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
variable {Z H I J T U : Box} {z h i j t r : ℝ}

lemma Valid.ip (a : Valid z h i j) : 0 < i := a.zp.trans_le a.ilower
lemma Valid.jp (a : Valid z h i j) : 0 < j := a.jpos
lemma Valid.hpos (a : Valid z h i j) : 0 < h := lt_of_lt_of_le (by norm_num) a.hp
lemma Valid.bpos (a : Valid z h i j) : 0 < b z h j := add_pos (add_pos a.jp a.hpos) a.zp
lemma Valid.Apos (a : Valid z h i j) : 0 ≤ A z h i j := div_nonneg a.nonneg a.ip.le
lemma Valid.Rpos (a : Valid z h i j) : 0 ≤ R z h j :=
  (div_nonneg (le_max_right _ _) a.bpos.le).trans (le_max_left ..)

lemma C_holds (hz:Z.Holds z) (hh:H.Holds h) :
    (Euler.cBox Z H (160/1000)).Holds (C z h) := by
  refine Euler.cBox_holds hz hh ?_
  convert (Box.ofNat_holds 160).div (Box.ofNat_holds 1000) using 1
  norm_num

lemma beats_true (a : Valid z h i j) {Q K : Box}
    (hQ:Q.Holds (j*m z h j)) (hj:J.Holds j) (hK:K.Holds (C z h))
    (ht:T.Holds t) (hu:U.Holds r) (hr:0 ≤ r) (hb:beats Q J K T U) :
    r*A z h i j < t := by
  let V := Box.value (U.hi+1)
  have high : (overHi U).Holds V := fun _ => ⟨le_rfl,le_rfl⟩
  have hw : U.ok=true := by
    have hv := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hb).1).1
    change ((((Q.ok && ((T.ok && U.ok) && _)) && (0:Box).ok) &&
      ((Q.ok && ((T.ok && U.ok) && _)) && (0:Box).ok)) && (0:Box).ok) = true at hv
    simp only [Bool.and_eq_true] at hv
    exact hv.1.1.1.2.1.2
  have hv : r<V := (hu hw).2.trans_lt (Box.val_strict (show U.hi<U.hi+1 by omega))
  have hp := hr.trans_lt hv
  have hs := ((hQ.sub (ht.div high)).top Box.zero_holds).sq.below
    ((((show (4:Box).Holds 4 by simpa using Box.ofNat_holds 4).mul hj)).mul hK) hb
  have he := Euler.discriminate a.jp a.ip hs
  refine (mul_le_mul_of_nonneg_right hv.le a.Apos).trans_lt ?_
  rw [A,←mul_div_assoc,div_lt_iff₀ a.ip]
  have hi := mul_pos hp he
  rw [show V*(j*i^2-(j*m z h j-t/V)*i+C z h)=
      V*(j*i^2-j*m z h j*i+C z h)+t*i by field_simp;ring] at hi
  unfold Euler.W
  unfold C m at hi
  linarith only [hi]

#print axioms beats_true
end Colouring.Continuum.Residual.Support
