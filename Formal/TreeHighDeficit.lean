module

public import TreeLargerCut

@[expose] public section


/-! A04. Recover the whole high-child deficit at the larger cut, including
the elementary estimate (6) and the numerical bound for the second box. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open ZPlateau Removal

private theorem larger_cost {A B q t u d : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (ht : 0.365<t) (hq : q<0.375) (hu : u=1-q-t) (hd : d=q-t) (hp : 0 ≤ d)
    (hs : d ≤ 0.003) :
    A*B+A*(B+(1-q)*d)+q*(A*B/u+d*((t*A+q*B)/u))+q^2*d^2+d*A*B/t ≤
      0.9*(A+B)^2+1.25*d*(A+B)+0.145*d^2 := by
  have htq : t ≤ q := by linarith only [hd,hp]
  have hq₀ : 0 < q := by linarith only [ht,htq]
  have ht₀ : 0 < t := by linarith only [ht]
  have hu₀ : 0 < u := by linarith only [hu,hq,htq]
  have h₁ : q/u ≤ 1.5 := (div_le_iff₀ hu₀).mpr (by linarith only [hu,hq,htq])
  have h₂ : d/t ≤ 0.1 := (div_le_iff₀ ht₀).mpr (by linarith only [ht,hs])
  have h₃ : t*A+q*B ≤ 0.375*(A+B) := by
    linarith only [mul_le_mul_of_nonneg_right (htq.trans hq.le) ha,mul_le_mul_of_nonneg_right hq.le hb]
  have h₄ : (1-q)*A ≤ 0.64*(A+B) := by
    linarith only [hb,mul_le_mul_of_nonneg_right (show 1-q ≤ 0.64 by linarith) ha]
  have h₅ : q^2 ≤ 0.145 := by
    linarith only [pow_le_pow_left₀ hq₀.le hq.le 2]
  have h₆ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg ha hb)
  have h₇ := mul_le_mul_of_nonneg_right h₂ (mul_nonneg ha hb)
  have h₈ := mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₃
    (add_nonneg (mul_nonneg ht₀.le ha) (mul_nonneg hq₀.le hb)) (by norm_num)) hp
  simp only [div_eq_mul_inv] at h₆ h₇ h₈ ⊢
  linarith only [h₆,h₇,h₈,sq_nonneg (A-B),mul_le_mul_of_nonneg_left h₄ hp,
    mul_le_mul_of_nonneg_right h₅ (sq_nonneg d),mul_nonneg hp (add_nonneg ha hb)]

namespace Endpoint

variable {f g : Rule} {e X s m : I} (a : Endpoint f g e X s m)
include a

theorem high_cost (ht : 0.365<t g) (hq : q g<0.375) (hd : q g-t g≤0.003) :
    let E := area g+area (flipOuter g)
    let d := q g-t g
    Child.highLoss g (lowerCut g) (1-2*q g) ≤ 0.9*E^2+1.25*d*E+0.145*d^2 := by
  have ho : overflow g = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    exact fun x hx => max_eq_right (sub_nonpos.mpr (a.flat.cap x hx))
  have h := a.term.sel
  exact (Intermediate.larger_cut h ht hq ho).trans (larger_cost
    (area_nonneg h.meas h.alt h.min)
    (area_nonneg (flipOuter_meas h.meas) (flipOuter_alt h.alt)
      (flipOuter_minimal h.meas h.min))
    ht hq rfl rfl (sub_nonneg.mpr h.orient) hd)

theorem high_deficit (ht : 0.365<t g) (hq : q g<0.375)
    (he : area g+area (flipOuter g)<0.0013) (hd : q g-t g≤0.003) :
    Child.highLoss g (lowerCut g) (1-2*q g) ≤ 0.0000078 := by
  have h := a.term.sel
  have hp := add_nonneg (area_nonneg h.meas h.alt h.min)
    (area_nonneg (flipOuter_meas h.meas) (flipOuter_alt h.alt)
      (flipOuter_minimal h.meas h.min))
  have hd' : 0 ≤ q g-t g := sub_nonneg.mpr h.orient
  apply (a.high_cost ht hq hd).trans
  linarith only [pow_le_pow_left₀ hp he.le 2,pow_le_pow_left₀ hd' hd 2,
    mul_le_mul hd he.le hp (by norm_num)]
#print axioms high_deficit
end Endpoint
end Colouring.Continuum
