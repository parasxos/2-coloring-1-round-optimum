module

public import Mathlib

@[expose] public section

/-!
C11. Signed tests supported in (0,s). Their quadratic constraints give
an affine inequality in an arbitrary real parameter.
-/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Half

def mid (s : I) : I := ⟨(s:ℝ)/2,div_nonneg s.2.1 (by norm_num),(half_le_self s.2.1).trans s.2.2⟩
def one (s : I) := (Ioo (0:I) s).indicator (1 : I → ℝ)
def split (s : I) (i : I) :=
  (Ioo (mid s) s).indicator (1 : I → ℝ) i - (Ioo (0:I) (mid s)).indicator (1 : I → ℝ) i

variable {s : I}

lemma interior (hs : 0 < s) : mid s ∈ Ioo (0:I) s :=
  ⟨half_pos (show (0:ℝ) < s from hs),half_lt_self (show (0:ℝ) < s from hs)⟩

lemma one_meas (s : I) : Measurable (one s) := measurable_const.indicator measurableSet_Ioo
lemma split_meas (s : I) : Measurable (split s) :=
  (measurable_const.indicator measurableSet_Ioo).sub (measurable_const.indicator measurableSet_Ioo)
lemma one_bound (s i : I) : |one s i| ≤ 1 := by
  simp [one,indicator]; split <;> norm_num
lemma split_bound (s i : I) : |split s i| ≤ 1 := by
  simp only [split,indicator,Pi.one_apply]; split_ifs <;> norm_num

lemma one_int (s : I) : Integrable (one s) volume :=
  (integrable_const 1).indicator measurableSet_Ioo
lemma split_int (s : I) : Integrable (split s) volume :=
  ((integrable_const 1).indicator measurableSet_Ioo).sub
    ((integrable_const 1).indicator measurableSet_Ioo)

private lemma len {a b : I} (h : a ≤ b) :
    volume.real (Ioo a b) = (b:ℝ)-a := by
  rw [measureReal_def,unitInterval.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr h)]

lemma one_mass (s : I) : (∫ i, one s i) = (s:ℝ) := by
  rw [one,integral_indicator_one measurableSet_Ioo,len (show (0:I) ≤ s from s.2.1)]
  simp

lemma split_mass (hs : 0 < s) : (∫ i, split s i) = 0 := by
  have e := interior hs
  unfold split
  erw [integral_sub ((integrable_const 1).indicator measurableSet_Ioo)
      ((integrable_const 1).indicator measurableSet_Ioo),
    integral_indicator_one measurableSet_Ioo,integral_indicator_one measurableSet_Ioo,
    len e.2.le, len e.1.le]
  simp [mid]
  ring

lemma split_vanish (s i : I) (h : i ∉ Ioo (0:I) s) : split s i = 0 := by
  have a : i ∉ Ioo (mid s) s := fun e => h ⟨lt_of_le_of_lt (mid s).2.1 e.1,e.2⟩
  have b : i ∉ Ioo (0:I) (mid s) :=
    fun e => h ⟨e.1,e.2.trans_le (show mid s ≤ s from half_le_self s.2.1)⟩
  rw [split,indicator_of_notMem a,indicator_of_notMem b,sub_self]

theorem coefficients {τ d A C u v : ℝ} (ha : A < τ*d) (hc : C < τ*d)
    (hu : 0 ≤ u) (hv : v ≤ 0) (e : 0 ≤ u*v)
    (h : ∀ t : ℝ, τ*d*((A+t*u)+(C+t*v))-(A+t*u)*(C+t*v) ≤ τ*d^2) :
    u = 0 ∧ v = 0 := by
  have ev : u*v = 0 := le_antisymm (mul_nonpos_of_nonneg_of_nonpos hu hv) e
  let m := (τ*d-A)*v+(τ*d-C)*u
  let b := τ*d^2+ A*C-τ*d*(A+C)
  have he (t : ℝ) : t*m ≤ b := by
    unfold m b
    linarith only [h t,congrArg (fun z => t^2*z) ev]
  have hm : m = 0 := by
    by_contra hn
    have q := he ((b+1)/m)
    rw [div_mul_cancel₀ _ hn] at q
    linarith
  unfold m at hm
  rcases mul_eq_zero.mp ev with e|e
  · rw [e,mul_zero,add_zero] at hm
    exact ⟨e,(mul_eq_zero.mp hm).resolve_left (sub_pos.mpr ha).ne'⟩
  · rw [e,mul_zero,zero_add] at hm
    exact ⟨(mul_eq_zero.mp hm).resolve_left (sub_pos.mpr hc).ne',e⟩

#print axioms coefficients
end Colouring.Continuum.Half
