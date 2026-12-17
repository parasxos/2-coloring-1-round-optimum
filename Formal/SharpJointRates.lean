module

public import SharpJointRebate

@[expose] public section


/-! W16, reversed orientation. Two linear width costs, plus the
product of the two width integrals. The estimates use the corrected
displaced comparison with 0.231 in the numerator. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Weighted

def ca (f k:ℝ) := (1+f/k)*(2+0.231/(f-0.07))
def cb (q c z f k:ℝ) := 2.4-0.89+(2*q-0.6*c+z)/f+f/k
def cross (f k:ℝ) := (1+f/k)/(f*(f-0.07))

variable {f k d c z q:ℝ}

lemma ca_bound (hf:0.225≤f) (hk:0.29≤k) (hw:0.887-2*f≤k) :
    ca f k≤4.37+7.5*f := by
  have hp:0<f := by linarith only [hf]
  have hm:0<f-0.07 := by linarith only [hf]
  rcases le_total f 0.24 with h|h
  · have hh:0.407≤k := by linarith only [h,hw]
    apply le_trans (b:=ca f 0.407) (by unfold ca;gcongr)
    unfold ca
    field_simp
    linarith only [hf,pow_le_pow_left₀ (by norm_num) hf 2]
  apply le_trans (b:=ca f 0.29) (by unfold ca;gcongr)
  unfold ca
  field_simp
  linarith only [h,pow_le_pow_left₀ (by norm_num) h 2]

lemma cb_bound (hf:0.225≤f) (hk:0.29≤k) (hd:-0.07≤d) (hd':d≤0.045)
    (hc:c≤0.161) (hz:0≤z) (hq:q=f+d+c) :
    cb q c z f k≤4.2+7.5*(f+d+z) := by
  have hp:0<f := by linarith only [hf]
  have h₀ : (2*d)/f-7.5*d≤0.525 := by
    rcases le_total d 0 with h|h
    · linarith only [hd,div_nonpos_of_nonpos_of_nonneg
        (show 2*d≤0 by linarith only [h]) hp.le]
    have he:2*d/f≤0.4 := (div_le_iff₀ hp).mpr (by linarith only [hd',hf])
    linarith only [he,h]
  have ht:z/f≤7.5*z := (div_le_iff₀ hp).mpr
    (by linarith only [hz,mul_le_mul_of_nonneg_left hf hz])
  have hh:1.4*c/f≤1.002 := (div_le_iff₀ hp).mpr (by linarith only [hc,hf])
  have he:(2*q-0.6*c+z)/f=2+2*d/f+1.4*c/f+z/f := by rw [hq];field_simp;ring
  rw [cb,he]
  have hw:=div_le_div_of_nonneg_left hp.le (by norm_num:(0:ℝ)<0.29) hk
  norm_num at hw
  linarith only [h₀,hw,ht,hh,hf]

lemma cross_bound (hf:0.225≤f) (hk:0.29≤k) :
    cross f k+7.5/k≤100 := by
  have hp:0<f := by linarith only [hf]
  have hm:0<f-0.07 := by linarith only [hf]
  have hk':0<k := by linarith only [hk]
  have he:cross f k=(1/f+1/k)/(f-0.07) := by rw [cross];field_simp
  rw [he]
  apply le_trans (b:=(1/0.225+1/0.29)/(0.225-0.07)+7.5/0.29)
  · gcongr
  norm_num

lemma reverse_fees {A B W:ℝ}
    (hf:0.225≤f) (hk:0.29≤k) (hd:-0.07≤d) (hd':d≤0.045)
    (hc:c≤0.161) (hz:0≤z) (hu:z≤0.068) (hq:q=f+d+c)
    (hK:k=1-2*f-d-z) (ha:0≤A) (hb:0≤B) (ht:A+B≤0.013)
    (hw:k*(f*A+(f+d+z)*B)-A*B≤k*W) :
    ca f k*A+cb q c z f k*B+cross f k*A*B < 0.062+7.5*W := by
  have h₁:=ca_bound hf hk (by linarith only [hK,hd',hu])
  have h₂:=cb_bound hf hk hd hd' hc hz hq
  have h₃:=cross_bound hf hk
  have hk':0<k := by linarith only [hk]
  have hm : 7.5*(f*A+(f+d+z)*B) ≤ 7.5*W+(7.5/k)*(A*B) := by
    apply le_of_mul_le_mul_left _ hk'
    rw [mul_add k (7.5*W),←mul_assoc k (7.5/k),mul_div_cancel₀ _ hk'.ne']
    linarith only [hw]
  linarith only [ht,hb,sq_nonneg (A-B),mul_le_mul_of_nonneg_right ht (add_nonneg ha hb),
    mul_le_mul_of_nonneg_right h₁ ha,mul_le_mul_of_nonneg_right h₂ hb,
    mul_le_mul_of_nonneg_right h₃ (mul_nonneg ha hb),hm]

#print axioms reverse_fees
end Colouring.Continuum.Residual.Localize.Joint
