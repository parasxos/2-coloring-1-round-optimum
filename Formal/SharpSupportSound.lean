module

public import SharpSupportSigns

@[expose] public section


/-! W02 and W04. Soundness of the entire partition. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
variable {Z H I J T U : Box} {z h i j t r : ℝ}
open Colouring.Sharp.Cover (split_holds)
namespace Valid
variable (a:Valid z h i j) (hz:Z.Holds z) (hh:H.Holds h) (hj:J.Holds j)
include a hz hh hj

lemma stage {s:Stage} (hw:Support.test Z H J s) : Conclusion z h i j := by
  have hM := (Box.one_holds.sub (two_holds.mul hh)).sub hz
  have hm := hM.sub hj
  have hL := (hj.mul hm).cap ((hM.sq.div four_holds).sub
    (hj.sub (hM.div two_holds)).sq) (by linarith)
  have hc := C_holds hz hh
  have hd := δ_holds hz hh hj
  cases s with
  | infeasible => exact (Bool.false_ne_true ((a.reject_false hz hh hj).symm.trans hw)).elim
  | early => exact (a.test.not_gt (beats_true a hL hj hc hd (r_holds hz hh hj) a.Rpos hw)).elim
  | later =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hw
    exact ⟨a.first_sound hz hh hj hc hL hl,fun hs =>
      (hs.not_gt (beats_true a hL hj hc hd (next_holds hz hh hj) (le_max_right ..) hr)).elim⟩
  | final =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hw
    exact ⟨a.first_sound hz hh hj hc hL hl,fun _ => a.last_sound hz hh hj hc hL hr⟩

theorem verify_sound {c:Split} (hc : verify Z H J c = true) : Conclusion z h i j := by
  induction c generalizing Z H J with
  | leaf s => exact a.stage hz hh hj (s:=s) hc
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
end Valid
end Colouring.Continuum.Residual.Support
