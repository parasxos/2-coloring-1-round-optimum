module

public import TreeTail

@[expose] public section


/-! Exact real parameters and rational isolating intervals for the tree. -/

open Set
namespace Colouring.Tree
noncomputable section

theorem first_root : ∃ r : ℝ,
    r ∈ Icc 0.322185354626085592911470710 0.322185354626085592911470711 ∧
    r^3+3*r = 1 := by
  apply intermediate_value_Icc (f := fun r : ℝ => r^3 + 3*r) (by norm_num)
    (by fun_prop)
  constructor <;> norm_num

def r := first_root.choose

theorem r_bounds : r ∈ Icc 0.322185354626085592911470710 0.322185354626085592911470711 :=
  first_root.choose_spec.1

theorem r_eq : r^3 + 3*r = 1 := first_root.choose_spec.2

theorem r_unique {x : ℝ} (h : x^3+3*x = 1) : x = r := by
  have hp : 0 < x^2+x*r+r^2+3 := by nlinarith [sq_nonneg (x+r),sq_nonneg x,sq_nonneg r]
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (x-r)*(x^2+x*r+r^2+3) = 0 by linarith [r_eq])).resolve_right hp.ne'

theorem coeff_bounds : coeff r ∈ Icc (-1.540940138804406399663229) (-1.540940138804406399663227) := by
  obtain ⟨hl,hu⟩ := r_bounds
  have hr := congrArg (fun x : ℝ => r*x) r_eq
  have h₀ : (0.322185354626085592911470710:ℝ)^2 ≤ r^2 :=
    pow_le_pow_left₀ (by norm_num) hl 2
  have h₁ : r^2 ≤ (0.322185354626085592911470711:ℝ)^2 :=
    pow_le_pow_left₀ (by linarith) hu 2
  unfold coeff
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    linarith

def cubic (v : ℝ) := (3*coeff r + 8)*v^3 - 9*v^2 + 6*v - 1

theorem second_root : ∃ u : ℝ,
    u ∈ Icc 0.2546266505614306973174 0.2546266505614306973175 ∧ cubic u = 0 := by
  apply intermediate_value_Icc (f := cubic) (by norm_num)
    (by unfold cubic; fun_prop)
  obtain ⟨hl,hu⟩ := coeff_bounds
  constructor <;> unfold cubic <;> linarith

def u := second_root.choose

theorem u_bounds : u ∈ Icc 0.2546266505614306973174 0.2546266505614306973175 :=
  second_root.choose_spec.1

theorem u_eq : (3*coeff r + 8)*u^3 - 9*u^2 + 6*u - 1 = 0 := second_root.choose_spec.2

theorem u_unique {x : ℝ} (hx : x ∈ Icc 0.2546266 0.2546267) (h : cubic x = 0) : x = u := by
  obtain ⟨hl,hu⟩ := u_bounds
  have hc : 0 < 3*coeff r + 8 := by linarith [coeff_bounds.1]
  have hp : 0 < (3*coeff r + 8)*(x^2 + x*u + u^2) - 9*(x+u) + 6 := by
    have H : 0 ≤ x^2 + x*u + u^2 := by nlinarith [sq_nonneg (x+u),sq_nonneg x,sq_nonneg u]
    linarith [mul_nonneg hc.le H, hx.2]
  unfold cubic at h
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (x-u)*((3*coeff r + 8)*(x^2 + x*u + u^2) - 9*(x+u) + 6) = 0
    by linarith [u_eq])).resolve_right hp.ne'

def treeValue := value r u

theorem treeValue_bounds :
    treeValue ∈ Ioo 0.241158385084462854 0.241158385084462855 := by
  obtain ⟨hl,hu⟩ := u_bounds
  have he := congrArg (fun x : ℝ => u*x) u_eq
  have h0 : 0 ≤ u := by linarith
  have h1 := pow_le_pow_left₀ (by norm_num) hl 2
  have h2 := pow_le_pow_left₀ h0 hu 2
  have h3 := pow_le_pow_left₀ (by norm_num) hl 3
  have h4 := pow_le_pow_left₀ h0 hu 3
  unfold treeValue value
  constructor <;> linarith

end
end Colouring.Tree
