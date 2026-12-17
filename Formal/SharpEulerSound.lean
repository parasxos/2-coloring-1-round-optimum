module

public import SharpEulerBounds

@[expose] public section


/-! R11 and R12. A checked negative discriminant contradicts the
necessary scalar inequality. Every bisection includes both endpoints. -/
namespace Colouring.Continuum.Residual.Euler
open Colouring.Dyadic
open Colouring.Sharp.Cover (split_holds)

lemma discriminate {A B C x:ℝ} (ha : 0 < A) (hx : 0 < x)
    (ht : max B 0 ^ 2 < 4*A*C) : 0 < A*x^2-B*x+C := by
  apply pos_of_mul_pos_right _ ha.le
  linarith only [sq_nonneg (2*A*x-max B 0),ht,
    mul_le_mul_of_nonneg_left (le_max_left B 0) (mul_pos ha hx).le]

variable {Z H S J : Box} {z h s i j:ℝ}

theorem up_holds (a : Box) : (up a).Holds (Box.value a.hi) :=
  fun _ => ⟨le_rfl,le_rfl⟩

private lemma two_holds : (2:Box).Holds 2 := by simpa using Box.ofNat_holds 2
private lemma four_holds : (4:Box).Holds 4 := by simpa using Box.ofNat_holds 4

namespace Feasible
variable (a:Feasible z h s i j)
  (hz:Z.Holds z) (hh:H.Holds h) (hs:S.Holds s) (hj:J.Holds j)
include a hz hh hs hj

lemma reject_false : reject Z H S J = false := by
  have hb := (hj.add hh).add hz
  have hM := (Box.one_holds.sub (two_holds.mul hh)).sub hz
  have hm := hM.sub hj
  have hc := cBox_holds hz hh hs
  by_contra ht
  have he := Bool.eq_true_of_not_eq_false ht
  simp only [reject,Bool.or_eq_true,Bool.and_eq_true] at he
  rcases he with (((he|he)|he)|he)|⟨he,hf⟩
  · exact (sub_nonneg.mpr a.right).not_gt ((hb.sub (two_holds.mul hz)).negative he)
  · linarith only [(hm.sub hz).negative he,a.total,a.ilower]
  · exact (sub_nonneg.mpr a.cube).not_gt ((hM.cube.sub ((Box.ofNat_holds 27).mul hc)).negative he)
  · exact (sub_nonneg.mpr a.jm).not_gt (((hj.mul hm.sq).sub (four_holds.mul hc)).negative he)
  exact (sub_nonneg.mpr (a.vertex (sub_pos.mp (((two_holds.mul hz).sub hm).pos he)))).not_gt
    ((((hj.mul hz).mul (hm.sub hz)).sub hc).negative hf)

lemma test_sound (ht : test Z H S J = true) : R z h j*W z h s i j < δ z h j*b z h j*i := by
  have hb := (hj.add hh).add hz
  have hM := (Box.one_holds.sub (two_holds.mul hh)).sub hz
  have hm := hM.sub hj
  have hc := cBox_holds hz hh hs
  have hd := δBox_holds hz hh hj
  have hr := rBox_holds hz hh hj
  let V := rBox Z H J
  let U := Box.value V.hi
  have hu : (up V).Holds U := up_holds V
  have hk := (hj.mul hm).cap ((hM.sq.div four_holds).sub
    (hj.sub (hM.div two_holds)).sq) (by linarith)
  have he := ((hu.mul hk).sub (hd.mul hb)).top Box.zero_holds
  rw [test,a.reject_false hz hh hs hj,Bool.false_or] at ht
  have hw : V.ok = true := by
    have hg : (4*(up V).sq*J*cBox Z H S).ok = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ht).1).2
    change ((((4:Box).ok && ((V.ok && V.ok) && (0:Box).ok)) && J.ok) && (cBox Z H S).ok) = true at hg
    simp only [Bool.and_eq_true_iff] at hg
    exact hg.1.1.2.1.1
  have hU : R z h j ≤ U := (hr hw).2
  have hp := he.sq.below (((four_holds.mul hu.sq).mul hj).mul hc) ht
  have hw' : 0 < U := a.positive.trans_le hU
  have hl := discriminate (mul_pos hw' a.jpos) a.ipos (C:=U*C z h s)
    (B:=U*(j*(1-2*h-z-j))-δ z h j*(j+h+z)) (by linarith only [hp])
  refine (mul_le_mul_of_nonneg_right hU a.nonneg).trans_lt ?_
  unfold W b
  linarith only [hl]

theorem verify_sound {c:Split} (hc : verify Z H S J c = true) :
    R z h j*W z h s i j < δ z h j*b z h j*i := by
  induction c generalizing Z H J with
  | leaf => exact a.test_sound hz hh hs hj hc
  | x _ _ hl hr =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp hc
    rcases split_holds hz with p|p
    · exact hl p hh hj l
    exact hr p hh hj r
  | y _ _ hl hr =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp hc
    rcases split_holds hh with p|p
    · exact hl hz p hj l
    exact hr hz p hj r
  | w _ _ hl hr =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp hc
    rcases split_holds hj with p|p
    · exact hl hz hh p l
    exact hr hz hh p r

#print axioms verify_sound
end Feasible
end Colouring.Continuum.Residual.Euler
