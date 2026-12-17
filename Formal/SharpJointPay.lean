module

public import SharpJointData
public import SharpJointSound
public import SharpJointCovered

@[expose] public section


/-! W16. Conversion of scalar losses to the two fees of the cover. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Dyadic Colouring.Weighted
variable {k d z H i j f c h B W A : ℝ}

lemma shell_fee (hk:0<k) (ha:0≤A) (hb:0≤B) (ht:A+B≤0.013)
    (hs:k*(i*A+j*B)-A*B≤k*W) : (i-fee k)*A+(j-fee k)*B≤W := by
  have he : k*fee k = 0.00325 := mul_div_cancel₀ _ hk.ne'
  apply le_of_mul_le_mul_left _ hk
  linarith only [hs,mul_le_mul_of_nonneg_right ht (add_nonneg ha hb),sq_nonneg (A-B),
    congrArg (· * A) he,congrArg (· * B) he]

private lemma price {p q a b:ℝ} (hp:0<p) (hq:0<q) (ha:0≤A) (hb:0≤B) (ht:A+B≤0.013)
    (hs:p*A+q*B≤W) :
    a*A+b*B ≤ min (0.013*max (max a 0) (max b 0))
      (W*max (max a 0/p) (max b 0/q)) := by
  refine le_min ?_ ?_
  · let r := max (max a 0) (max b 0)
    have h₀ : 0≤r := (le_max_right _ _).trans (le_max_left _ _)
    have h₁ : a≤r := (le_max_left _ _).trans (le_max_left _ _)
    have h₂ : b≤r := (le_max_left _ _).trans (le_max_right _ _)
    linarith only [mul_le_mul_of_nonneg_right ht h₀,
      mul_le_mul_of_nonneg_right h₁ ha,mul_le_mul_of_nonneg_right h₂ hb]
  let r := max (max a 0/p) (max b 0/q)
  have h₀ : 0≤r := (div_nonneg (le_max_right _ _) hp.le).trans (le_max_left _ _)
  have h₁ : a≤r*p := (le_max_left _ _).trans ((div_le_iff₀ hp).mp (le_max_left _ _))
  have h₂ : b≤r*q := (le_max_left _ _).trans ((div_le_iff₀ hq).mp (le_max_right _ _))
  linarith only [mul_le_mul_of_nonneg_right hs h₀,
    mul_le_mul_of_nonneg_right h₁ ha,mul_le_mul_of_nonneg_right h₂ hb]

theorem center_eq (k d H:ℝ) (hh:0<H+(1-k)/2) :
    baseF k d H = poly k d+slope k d H*((P k-H)*(H+(1-k)/2)) := by
  unfold baseF poly slope P
  rw [← mul_assoc,div_mul_eq_mul_div,div_mul_cancel₀ _ hh.ne']
  ring

namespace Data
variable (a:Data k d z H i j f c h B W)
include a

theorem positive :
    cost k d H f i j c h z B W < gain k d H f j c h z := by
  have hK : (Box.span (29/100) (625/1000)).Holds k :=
    Box.Holds.span ((Box.ofNat_holds 29).div (Box.ofNat_holds 100))
      ((Box.ofNat_holds 625).div (Box.ofNat_holds 1000))
      (by norm_num;linarith only [a.kp]) (by norm_num;linarith only [a.ku])
  have hD : (Box.span (-45/1000) (23/100)).Holds d :=
    Box.Holds.span ((Box.ofNat_holds 45).neg.div (Box.ofNat_holds 1000))
      ((Box.ofNat_holds 23).div (Box.ofNat_holds 100))
      (by norm_num;linarith only [a.dl]) (by norm_num;linarith only [a.du])
  have hZ : (Box.span 0 (68/1000)).Holds z :=
    Box.Holds.span Box.zero_holds ((Box.ofNat_holds 68).div (Box.ofNat_holds 1000))
      a.zp (by norm_num;linarith only [a.zu])
  exact a.sound hK hD hZ certified

theorem net (ha:0≤A) (ht:A+B≤0.013) (hs:k*(i*A+j*B)-A*B≤k*W)
    (hm:W+loss k d H z ≤ (P k-H)*(H+(1-k)/2)) :
    amountA k f i j c z B*A+amountB k f i c h*B+(1-k+h)*z*c/f <
      baseF k d H+z*(0.784+0.94*H-0.69*k-0.01*d)-1.9*z^2+
      1.44*(0.22*z+0.00029+6*c*(tilt H z j)^2) := by
  have hk : 0<k := by linarith only [a.kp]
  have hw : fee k<0.015 := (div_lt_iff₀ hk).mpr (by linarith only [a.kp])
  have hp : H+(1-k)/2>0 := by linarith only [a.hl,a.ku,a.zp]
  have he : (amountA k f i j c z B-slope k d H*(i-fee k))*A+
      (amountB k f i c h-slope k d H*(j-fee k))*B ≤ cost k d H f i j c h z B W :=
    price (by linarith only [hw,a.il]) (by linarith only [hw,a.jl]) ha a.bp ht
      (shell_fee hk ha a.bp ht hs)
  have htau : 0≤ slope k d H := by
    have hg : P k= k*(1-k)/2 := by unfold P;ring
    apply div_nonneg _ hp.le
    linarith only [a.hl,a.zp,a.ku,a.dl,hg,mul_nonneg hk.le (show 0≤1-k by linarith only [a.ku])]
  have hg := a.positive
  unfold gain at hg
  rw [center_eq k d H hp]
  simp only [div_eq_mul_inv] at hg hm ⊢
  linarith only [he,hg,mul_le_mul_of_nonneg_left hm htau,
    mul_le_mul_of_nonneg_left (shell_fee hk ha a.bp ht hs) htau]

#print axioms net
end Data
end Colouring.Continuum.Residual.Localize.Joint
