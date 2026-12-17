module

public import StrictPlateauLayer
public import StrictPlateauCore
public import SharpTailControl

@[expose] public section


/-! Z07. Estimate either outer interval using its corresponding overflow.
This bound applies even before comparing the two directions of overflow. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.ZPlateau

variable {f : Rule}

def right (f : Rule) := ∫ x in Ioo (edge f) 1, curveProduct f x

lemma tail_point (ha : Alternating f) (hu : 0 < u f) {x : I} (hx : x ∈ Ioo (edge f) 1) :
    curveProduct f x ≤
      (Ioo (edge f) (upperTrace f (edge f))).indicator (fun _ => u f*d f) x + d f*exc f x := by
  have hn : 0 < σ x := (show (0:ℝ) < 1-(x:ℝ) from sub_pos.mpr hx.2)
  have he : b f x ≤ (edge f:ℝ) := sub_le_sub_left (show t f ≤ (upperTrace (flipOuter f) (σ x):ℝ) from lowerCut_le_upperTrace _ hn) 1
  have lt : σ x < lowerCut (flipOuter f) := by
    rw [← unitInterval.symm_lt_symm,unitInterval.symm_symm]
    exact hx.1
  have z : B f x = 0 := inverse_zero lt
  have nz : 0 ≤ exc f x := measureReal_nonneg
  have nd : 0 ≤ d f := (tailWidth_box _ _).1
  have na := (a_box f x).1
  have eq : curveProduct f x = a f x*(b f x-A f x) := by
    rw [curve,z]; ring
  rw [eq]
  rcases lt_or_ge x (upperTrace f (edge f)) with h|h
  · rw [indicator_of_mem (show x ∈ Ioo (edge f) (upperTrace f (edge f)) from ⟨hx.1,h⟩),
      mul_comm (u f),← mul_add]
    have w : b f x-A f x ≤ u f+exc f x := by linarith only [lower_exc f x,he,u_edge f]
    exact (mul_le_mul_of_nonneg_left w na).trans (mul_le_mul_of_nonneg_right
      (tailWidth_anti ha hx.1.le) (add_nonneg hu.le nz))
  · rw [indicator_of_notMem (show x ∉ Ioo (edge f) (upperTrace f (edge f))
      from fun k => k.2.not_ge h),zero_add]
    have w : b f x ≤ A f x := he.trans (le_inverseTrace ha h)
    exact (mul_nonpos_of_nonneg_of_nonpos na (sub_nonpos.mpr w)).trans (mul_nonneg nd nz)

theorem tail_bound (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) (hu : 0 < u f) :
    right f ≤ u f*d f*(t f-d f) + d f*overflow f := by
  let R := Ioo (edge f) (1:I)
  let L := Ioo (edge f) (upperTrace f (edge f))
  have he : lowerCut f < edge f := (show q f < (edge f:ℝ) from
    sub_pos.mp ((u_edge f).symm.trans_gt hu))
  have hl : edge f ≤ upperTrace f (edge f) := exterior_trace hf ha h he
  have hsub : L ⊆ R := fun _ h' => ⟨h'.1,h'.2.trans_le (upperTrace _ _).2.2⟩
  have i₁ : IntegrableOn (L.indicator (fun _ => u f*d f)) R volume :=
    ((integrable_const _).indicator measurableSet_Ioo).integrableOn
  have i₂ := ((exc_int f).const_mul (d f)).integrableOn (s:=R)
  have w := setIntegral_mono_on (curve_int ha).integrableOn (i₁.add i₂)
    measurableSet_Ioo (fun _ hx => tail_point ha hu hx)
  simp only [Pi.add_apply] at w
  rw [integral_add i₁ i₂,setIntegral_indicator measurableSet_Ioo,inter_eq_self_of_subset_right hsub,
    setIntegral_const,smul_eq_mul,massIoo hl,integral_const_mul,exc_eq ha] at w
  have id : (upperTrace f (edge f):ℝ)-(edge f:ℝ) = t f-d f := by
    unfold d tailWidth
    change _ - (1-t f) = _
    ring
  rw [id,mul_comm (t f-d f)] at w
  exact w

#print axioms tail_bound
end Colouring.Continuum.ZPlateau
