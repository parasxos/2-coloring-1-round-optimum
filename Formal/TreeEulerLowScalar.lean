module

public import Mathlib

@[expose] public section


/-! R10. The price of a cube omission is absorbed together with
twice the interaction between the two interface bits. -/
noncomputable section
namespace Colouring.Continuum.Residual.Mark

theorem low_scalar {z h α β t b : ℝ} (hz : 0 < z) (hh : 0 < h)
    (ht : h ≤ t) (ht' : t ≤ α) (ha : h+z ≤ α) (hb : b∈Set.Icc (0:ℝ) z)
    (hd : 2*z ≤ β) :
    2*(h+z)*b + β*max (h+z-t-2*b) 0 + 3*z*(h+z)/β*(z-b) ≤
      2*z*(h+z) + (z*max 0 (β-2*(h+z)+3*z*(h+z)/β)/(α-h))*(α-t) := by
  let r := max (h+z-t-2*b) 0
  let d := 3*z*(h+z)/β
  let f := max 0 (β-2*(h+z)+d)
  have hc : 0 < h+z := add_pos hh hz
  have hp : 0 < α-h := by linarith only [ha,hz]
  have hw : d ≤ 2*(h+z) := by
    unfold d
    rw [div_le_iff₀ (by linarith only [hz,hd])]
    linarith only [mul_le_mul_of_nonneg_right hd hc.le,mul_pos hz hc]
  have hr : r ≤ z-b :=
    max_le (by linarith only [hb.1,ht]) (sub_nonneg.mpr hb.2)
  have hr' : r ≤ z*(α-t)/(α-h) := by
    apply max_le _ (div_nonneg (mul_nonneg hz.le (sub_nonneg.mpr ht')) hp.le)
    rw [le_div_iff₀ hp]
    linarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ha),mul_nonneg hb.1 hp.le]
  have he : (β-2*(h+z)+d)*r ≤ f*(z*(α-t)/(α-h)) :=
    mul_le_mul (le_max_right _ _) hr' (le_max_right _ _) (le_max_left _ _)
  have he' : f*(z*(α-t)/(α-h)) = (z*f/(α-h))*(α-t) := by ring
  rw [he'] at he
  change 2*(h+z)*b + β*r+d*(z-b) ≤ 2*z*(h+z)+(z*f/(α-h))*(α-t)
  linarith only [he,mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hw)]

#print axioms low_scalar
end Colouring.Continuum.Residual.Mark
