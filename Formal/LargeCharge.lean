module

public import LargePrimitive
public import LargeSupport
public import SharpLargeFinal
public import TreeLargeIntegrated

@[expose] public section


/-! A12. Integrate the area charge only below the switch point.
No restriction is placed on the length of the surviving interval. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Hessian Strip
open Colouring.Tree (both)
open Collapse (Bounded bbits)
variable {f g h : Rule} {e X s m l i y z : I} {r w x : I}

variable {d : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Prefix f g h l p)

open Scalar

lemma first_int (d z : I) (hd : d ≤ z) (u : ℝ) :
    (∫ x in Ioo d z, u+((x:ℝ)-d)) = u*((z:ℝ)-d)+((z:ℝ)-d)^2/2 := by
  let F := fun x : ℝ => u*(x-d)+(x-d)^2/2
  have he (x : ℝ) : HasDerivAt F (u+(x-d)) x := by
    have hh := (hasDerivAt_id' x).sub_const (d:ℝ)
    convert ((hh.const_mul u).add ((hh.pow 2).div_const 2)) using 1
    all_goals first | (funext y; simp [F]) | ring
  rw [interval_primitive (G:=fun x : ℝ => u+(x-d)) he (by fun_prop) hd]
  simp [F]

variable {P : I → ℝ}
lemma capped_charge (hp : Integrable P volume) (hd : d ≤ r)
    {k u E L : ℝ} (hu : 0 ≤ u) (he : 0 ≤ E) (hl : 0 ≤ L)
    (ht : ∀ᵐ w : I, d < w → P w ≤ k + (u+((w:ℝ)-d))*E ∧
      ((d:ℝ)+u*L ≤ (w:ℝ) → P w ≤ k)) :
    (∫ w in Ioo d r, P w) ≤ ((r:ℝ)-d)*k+u^2*(L+L^2/2)*E := by
  have hd' : (d:ℝ) ≤ r := hd
  let z : I := ⟨min (r:ℝ) ((d:ℝ)+u*L),le_min r.2.1 (add_nonneg d.2.1 (mul_nonneg hu hl)),
    (min_le_left _ _).trans r.2.2⟩
  have hz : d ≤ z := show (d:ℝ) ≤ (z:ℝ) from le_min hd' (le_add_of_nonneg_right (mul_nonneg hu hl))
  have hz' : z ≤ r := show (z:ℝ) ≤ (r:ℝ) from min_le_left _ _
  have hx : (z:ℝ)-d ≤ u*L := sub_le_iff_le_add'.mpr (min_le_right _ _)
  have hc : Integrable (fun w : I => u+((w:ℝ)-d)) volume :=
    (show Continuous (fun w : I => u+((w:ℝ)-d)) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h₁ : (∫ w in Ioo d z, P w) ≤ ∫ w in Ioo d z, k+(u+((w:ℝ)-d))*E := by
    refine setIntegral_mono_on_ae hp.integrableOn
      ((integrable_const _).add (hc.mul_const E)).integrableOn measurableSet_Ioo ?_
    exact ht.mono fun _ hw h => (hw h.1).1
  have h₂ : (∫ w in Ioo z r, P w) ≤ ∫ _ in Ioo z r, k := by
    refine setIntegral_mono_on_ae hp.integrableOn (integrable_const _) measurableSet_Ioo ?_
    filter_upwards [ht] with w hw h
    apply (hw (hz.trans_lt h.1)).2
    exact ((min_lt_iff.mp (show min (r:ℝ) ((d:ℝ)+u*L) < (w:ℝ) from h.1)).resolve_left
      (show ¬ (r:ℝ)<w from h.2.not_gt)).le
  rw [integral_add (integrable_const _) (hc.mul_const E).integrableOn,integral_mul_const,
    first_int d z hz,setIntegral_const,smul_eq_mul,massIoo hz] at h₁
  rw [setIntegral_const,smul_eq_mul,massIoo hz'] at h₂
  rw [split_interval hp hz hz']
  have hb : u*((z:ℝ)-d)+((z:ℝ)-d)^2/2 ≤ u^2*(L+L^2/2) := by
    linarith only [mul_le_mul_of_nonneg_left hx hu,
      pow_le_pow_left₀ (sub_nonneg.mpr (show (d:ℝ) ≤ z from hz)) hx 2]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hb he]

#print axioms capped_charge
end Colouring.Continuum.Large
