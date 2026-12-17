module

public import SharpChildSlope

@[expose] public section


/-! W13. The short-arm substitution retains the second-width cost.
Half of the arm is a common second substitution for both tests. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Child
variable {z f j A B x m : ℝ}

lemma volume_bound (w:Shift z f j A B x m) (hf:0.144<f) (hu:f≤0.25)
    (hh:0.29<K z f j) (hb:B<0.011) (hv:0<V z f j A B (f/2))
    {a:ℝ} (ht:f/2≤a*(K z f j-f/2)) (ht':f-0.065≤a*(K z f j-0.065))
    (hw:A+a*B<0.065*(f-0.065)) :
    x<0.065 ∧ x+B/(K z f j-x)<0.065 := by
  let s := 0.065-B/(K z f j-0.065)
  have he : s≤0.065 := sub_le_self _ (div_nonneg w.gb (by linarith only [hh]))
  have hp : 0<s := sub_pos.mpr ((div_lt_iff₀ (by linarith only [hh])).mpr
    (by linarith only [hh,hb]))
  have hk : f/2<K z f j := by linarith only [hh,hu]
  have hs : s≤f/2 := by linarith only [he,hf]
  have hg : A<G z f j B (f/2) := by
    have hl := mul_le_mul_of_nonneg_right ht (div_nonneg w.gb (sub_nonneg.mpr hk.le))
    rw [mul_assoc a,mul_div_cancel₀ _ (sub_pos.mpr hk).ne'] at hl
    unfold G
    linarith only [hw,hl,sq_nonneg (f/2-0.065)]
  have hg' : A<G z f j B s := by
    have ht₀ : 0<K z f j-0.065 := by linarith only [hh]
    have hl := mul_le_mul_of_nonneg_right ht' (div_nonneg w.gb ht₀.le)
    rw [mul_assoc a,mul_div_cancel₀ _ ht₀.ne'] at hl
    have h₀ : A<s*(f-0.065) := by unfold s;linarith only [hw,hl]
    refine h₀.trans_le (mul_le_mul_of_nonneg_left ?_ hp.le)
    unfold s at he ⊢
    linarith only [div_le_div_of_nonneg_left w.gb ht₀ (sub_le_sub_left he (K z f j))]
  have hx := w.early_pair hp hs hk hv hg hg'
  have ht₀ : 0<K z f j-0.065 := by linarith only [hh]
  exact ⟨hx.trans_le he,by linarith only [show x<0.065-B/(K z f j-0.065) from hx,
    div_le_div_of_nonneg_left w.gb ht₀ (sub_le_sub_left (hx.trans_le he).le (K z f j))]⟩

lemma volume_payment (w:Shift z f j A B x m) (hh:0.29<K z f j)
    (hs:x+B/(K z f j-x)<0.065) (hw:A+0.534*B<0.12*(f-0.12)) :
    x+B/(K z f j-x)<f-0.12 ∧ 0.12*(x+B/(K z f j-x))≤A+0.534*B := by
  let e := B/(K z f j-x)
  have hp : 0≤e := div_nonneg w.gb (sub_nonneg.mpr w.high.le)
  change x+e<0.065 at hs
  have he : 0.12*e≤0.534*B := by
    have ht : (K z f j-x)*e=B := mul_div_cancel₀ _ (sub_pos.mpr w.high).ne'
    linarith only [ht,mul_le_mul_of_nonneg_right
      (show 0.225≤K z f j-x by linarith only [hh,hp,hs]) hp,hp]
  have ht : x*(f-x-e)≤A := w.volume_upper
  have hx : x+e<f-0.12 := by
    by_contra! h
    linarith only [hw,ht,he,mul_nonneg (show 0≤0.12-x by linarith only [hs,hp])
      (sub_nonneg.mpr h)]
  exact ⟨hx,by linarith only [he,ht,mul_le_mul_of_nonneg_left hx.le w.low]⟩

#print axioms volume_bound
#print axioms volume_payment
end Colouring.Continuum.Residual.Localize.Child
