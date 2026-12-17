module

public import SharpSupportHolds

@[expose] public section


/-! W02 and W04. Convert every strict dyadic test to a real
inequality for a single point in the box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
variable {Z H I J T U : Box} {z h i j t r : ℝ}

namespace Valid
variable (a:Valid z h i j) (hz:Z.Holds z) (hh:H.Holds h) (hj:J.Holds j)
include a hz hh hj

lemma reject_false : Euler.reject Z H (160/1000) J = false := by
  have hb := (hj.add hh).add hz
  have hM := (Box.one_holds.sub (two_holds.mul hh)).sub hz
  have hm := hM.sub hj
  have hc := C_holds hz hh
  by_contra ht
  have he := Bool.eq_true_of_not_eq_false ht
  simp only [Euler.reject,Bool.or_eq_true,Bool.and_eq_true] at he
  rcases he with (((he|he)|he)|he)|⟨he,hf⟩
  · exact (sub_nonneg.mpr a.right).not_gt ((hb.sub (two_holds.mul hz)).negative he)
  · linarith only [(hm.sub hz).negative he,a.total,a.ilower]
  · exact (sub_nonneg.mpr a.cube).not_gt ((hM.cube.sub ((Box.ofNat_holds 27).mul hc)).negative he)
  · have hl := ((hj.mul hm.sq).sub (four_holds.mul hc)).negative he
    have hu := a.nonneg
    unfold Euler.W at hu
    unfold C at hl
    linarith only [hu,hl,mul_nonneg a.jp.le (sq_nonneg (1-2*h-z-j-2*i))]
  have hl := (((hj.mul hz).mul (hm.sub hz)).sub hc).negative hf
  have hu := a.nonneg
  have ht := ((two_holds.mul hz).sub hm).pos he
  unfold Euler.W at hu
  unfold C at hl
  linarith only [hl,hu,mul_nonneg (mul_nonneg a.jp.le (sub_nonneg.mpr a.ilower))
    (show 0 ≤ i+z-(1-2*h-z-j) by linarith only [ht,a.ilower])]

variable {K L:Box} (hk:K.Holds (C z h)) (hl:L.Holds (j*m z h j))
include hk hl

lemma first_sound (hw:firstBox Z H J K L) : First z h i j := by
  have hb := (hj.add hh).add hz
  have hc := hh.add hz
  have hm := ((Box.one_holds.sub (two_holds.mul hh)).sub hz).sub hj
  have hp := hk.div hj
  have hB := ((hm.sq.div four_holds).sub hp).top Box.zero_holds
  rw [firstBox] at hw
  simp only [Bool.and_eq_true] at hw
  exact ⟨(two_holds.mul hc).below hb hw.1.1.1,
    beats_true a hl hj hk (hj.mul ((hh.mul hj).sub hz.sq)) hz a.zp.le hw.1.1.2,
    beats_true a hl hj hk (((four_holds.mul hh).mul hj).mul (hp.sub hz.sq))
      (((hB.add hz.sq).sub hp).top Box.zero_holds) (le_max_right ..) hw.1.2,
    ((hz.mul hj).mul (Box.one_holds.sub hb).sq).below ((four_holds.mul hc).mul hk) hw.2⟩

set_option maxHeartbeats 600000 in
lemma last_sound (hw:lastBox Z H J K L) : Last z h i j := by
  have hb := (hj.add hh).add hz
  have hc := hh.add hz
  have hm := ((Box.one_holds.sub (two_holds.mul hh)).sub hz).sub hj
  have hp := hk.div hj
  have hB := ((hm.sq.div four_holds).sub hp).top Box.zero_holds
  have h₁ : (180/1000:Box).Holds 0.18 := ratio (n:=180) (d:=1000) (by norm_num)
  have h₂ : (480/1000:Box).Holds 0.48 := ratio (n:=480) (d:=1000) (by norm_num)
  have hlo := h₁.sub hh
  have hhi := h₂.sub hh
  have hd := (hh.mul hz).add (hc.mul hlo)
  have hs := ((hh.sq.mul hz).mul ((two_holds.mul hh).add hz)).div
    (hd.mul ((hh.mul hz).add (hc.mul hhi)))
  have ht := ((hh.sq.mul (hlo.sub hz)).div hd).sub (hs.mul hlo)
  rw [lastBox] at hw
  simp only [Bool.and_eq_true] at hw
  rcases hw with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e₁,e₂⟩,e₃⟩,e₄⟩,e₅⟩,e₆⟩,e₇⟩,e₈⟩,e₉⟩,e₁₀⟩,e₁₁⟩,e₁₂⟩
  refine ⟨hz.below (ratio (n:=77) (d:=1000) (by norm_num)) e₁,
    (ratio (n:=78) (d:=1000) (by norm_num)).below hh e₂,
    (ratio (n:=340) (d:=1000) (by norm_num)).below hb e₃,
    hb.below (ratio (n:=600) (d:=1000) (by norm_num)) e₄,
    hB.below (ratio (n:=40) (d:=1000) (by norm_num)) e₅,?_,
    (two_holds.mul hlo).below hm e₇,hm.below (two_holds.mul hhi) e₈,
    (hlo.mul (hm.sub hlo)).below hp e₉,(hhi.mul (hm.sub hhi)).below hp e₁₀,
    (hz.mul (Box.one_holds.sub hz)).below ((hlo.mul (Box.one_holds.sub hm)).add hp) e₁₁,
    ((hm.sub ht).top Box.zero_holds).sq.below ((four_holds.mul (Box.one_holds.add hs)).mul hp) e₁₂⟩
  have hv : (50/1000:Box).Holds 0.05 := ratio (n:=50) (d:=1000) (by norm_num)
  simpa only [one_mul] using beats_true a hl hj hk hv Box.one_holds zero_le_one e₆

#print axioms first_sound
#print axioms last_sound
end Valid
end Colouring.Continuum.Residual.Support
