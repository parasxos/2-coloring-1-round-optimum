module

public import StrictHalfOrder

@[expose] public section

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Half

def addSplit (s : I) (t : ℝ) (i : I) := one s i + t*split s i

lemma moment_add {u : I → ℝ} (hu : Measurable u) (hb : ∀ i, |u i| ≤ 1) (s : I) (t : ℝ) :
    moment (addSplit s t) u = moment (one s) u + t*moment (split s) u := by
  have e : (fun i => addSplit s t i * u i) =
      fun i => one s i*u i + t*(split s i*u i) := by
    funext i; unfold addSplit; ring
  unfold moment
  rw [e,integral_add (bound hu hb (one_int s)) ((bound hu hb (split_int s)).const_mul t),
    integral_const_mul]

def Tests (τ : ℝ) (s : I) (u v : I → ℝ) : Prop :=
  ∀ b : I → ℝ, Measurable b → (∃ B : ℝ, ∀ i, |b i| ≤ B) → (∀ i, s ≤ i → b i = 0) →
    let z := ∫ i, b i
    let A := moment b u
    let C := moment b v
    τ*z*(A+C)-A*C ≤ τ*z^2

theorem rigid {u v : I → ℝ} {s : I} {τ : ℝ} (hs : 0 < s)
    (hu : Measurable u) (hbu : ∀ i, |u i| ≤ 1)
    (hv : Measurable v) (hbv : ∀ i, |v i| ≤ 1)
    (hcu : ∃ c < τ, ∀ i ∈ Ioo (0:I) s, u i ≤ c)
    (hcv : ∃ c < τ, ∀ i ∈ Ioo (0:I) s, v i ≤ c)
    (hmu : MonotoneOn u (Ioo (0:I) s)) (hmv : AntitoneOn v (Ioo (0:I) s))
    (h : Tests τ s u v) : ∀ i ∈ Ioo (0:I) s, u i = u (mid s) ∧ v i = v (mid s) := by
  have a := split_order hs hu hbu hmu
  have b := split_order hs (u:=fun i => -v i) hv.neg
    (by intro i; simpa using hbv i)
    (fun _ hx _ hy hxy => neg_le_neg (hmv hx hy hxy))
  have neg : moment (split s) (fun i => -v i) = -moment (split s) v := by
    simp [moment,integral_neg]
  rw [neg] at b
  have e : 0 ≤ moment (split s) u * moment (split s) v := by
    have e := h (split s) (split_meas s) ⟨1,split_bound s⟩
      (fun i hi => split_vanish s i (fun e => e.2.not_ge hi))
    dsimp only at e
    rw [split_mass hs] at e
    linarith only [e]
  have z (t : ℝ) : (∫ i, addSplit s t i) = (s:ℝ) := by
    unfold addSplit
    rw [integral_add (one_int s) ((split_int s).const_mul t),
      integral_const_mul,one_mass,split_mass hs,mul_zero,add_zero]
  have q (t : ℝ) := h (addSplit s t)
    ((one_meas s).add (measurable_const.mul (split_meas s)))
    ⟨1+|t|,fun i => by
      unfold addSplit
      apply (abs_add_le ..).trans
      rw [abs_mul]
      exact add_le_add (one_bound s i) (mul_le_of_le_one_right (abs_nonneg _) (split_bound s i))⟩
    (fun i hi => by
      have n : i ∉ Ioo (0:I) s := fun e => e.2.not_ge hi
      simp only [addSplit,split_vanish s i n,one,indicator_of_notMem n,mul_zero,add_zero])
  dsimp only at q
  simp only [z,moment_add hu hbu,moment_add hv hbv] at q
  obtain ⟨hu₀,hv₀⟩ := coefficients (one_lt hs hu hbu hcu) (one_lt hs hv hbv hcv)
    a.1 (neg_nonneg.mp b.1) e q
  intro i hi
  exact ⟨a.2 hu₀ i hi, neg_injective (b.2 (by rw [hv₀,neg_zero]) i hi)⟩

#print axioms rigid
end Colouring.Continuum.Half
