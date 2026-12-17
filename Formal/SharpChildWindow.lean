module

public import SharpChildCommon

@[expose] public section


/-! W13. The common displacement bound and the impossibility of
a reversed gap of at least .07 within this range. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Child
variable {z f j A B x m : ℝ}

namespace Window
variable (w:Window z f j A B) (d:Shift z f j A B x m)
include w d

lemma second : A<G z f j B 0.153 := by
  have hh := div_le_div_of_nonneg_left d.gb (by norm_num : (0:ℝ)<0.137)
    (show 0.137≤K z f j-0.153 by linarith only [w.room])
  unfold G
  norm_num at hh ⊢
  linarith only [hh,w.sum,w.hb,w.fl]

theorem limit : x<0.065 ∧ x+B/(K z f j-x)<0.07 := by
  let s := min 0.065 (0.07-40/9*B)
  have he : s≤0.065 := min_le_left ..
  have hu : s+40/9*B≤0.07 := by unfold s;linarith only [min_le_right (0.065:ℝ) (0.07-40/9*B)]
  have hs : 0<s := lt_min (by norm_num) (by linarith only [w.hb])
  have hk : s<K z f j := by linarith only [w.room,he]
  have hh : B/(K z f j-s)≤40/9*B := by
    have hh := div_le_div_of_nonneg_left d.gb (by norm_num : (0:ℝ)<0.225)
      (show 0.225≤K z f j-s by linarith only [w.room,he])
    norm_num at hh
    linarith only [hh]
  have hp : A < 0.18*s := by
    rw [show (0.18:ℝ)*s=min (0.18*0.065) (0.18*(0.07-40/9*B)) from
      mul_min_of_nonneg _ _ (by norm_num)]
    exact lt_min (by linarith only [w.ha]) (by linarith only [w.sum,w.ha])
  have hl : A<G z f j B s := by
    unfold G
    linarith only [hp,mul_le_mul_of_nonneg_right
      (show 0.18≤f-s-B/(K z f j-s) by linarith only [w.fl,hh,hu]) hs.le]
  have hw := d.early_pair hs (by linarith only [he] : s≤0.153)
    (by linarith only [w.room]) w.test (w.second d) hl
  exact ⟨hw.trans_le he,(d.bound hw hk).trans_le (by linarith only [hh,hu])⟩

lemma reversed : f-j<0.07 := by linarith only [d.range,(w.limit d).2]

#print axioms limit
end Window
end Colouring.Continuum.Residual.Localize.Child
