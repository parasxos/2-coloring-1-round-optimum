module

public import Sharp

@[expose] public section


/-!
Sharp shell bound with raw Lebesgue integrals. These are the integrals
that arise when slicing at the least coordinate of a uniform sample.
-/
open MeasureTheory ProbabilityTheory Set
open scoped unitInterval
namespace Colouring.Sharp
noncomputable section

abbrev Rule := I × I × I → ℝ
def Compressed (f : Rule) : Prop :=
  ∀ ⦃a b c d e g : I⦄, a ≤ d → e ≤ b → c ≤ g → f (a,b,c) ≤ f (d,e,g)

def square (t : I) (f : I → I → ℝ) :=
  ∫ x in Ioi t, ∫ y in Ioi t, f x y

def cube (t : I) (f : I → I → I → ℝ) :=
  ∫ x in Ioi t, ∫ y in Ioi t, ∫ z in Ioi t, f x y z

def meanShell (f : Rule) (t : I) :=
  square t (fun x y => f (t,x,y)) +
  square t (fun x y => f (x,t,y)) +
  square t (fun x y => f (y,x,t))

def overlapShell (f : Rule) (t : I) :=
  cube t (fun x y z => f (t,x,y)*f (z,t,x)) +
  cube t (fun x y z => f (y,x,t)*f (x,t,z))

private theorem unscale (t : I) (f : I → ℝ) :
    (∫ x, f (max t x) ∂ProbabilityTheory.cond volume (Ioi t)) =
      (1-(t:ℝ))⁻¹ * ∫ x in Ioi t, f x := by
  unfold ProbabilityTheory.cond
  rw [integral_smul_measure, unitInterval.volume_Ioi, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sub_nonneg.mpr t.2.2), smul_eq_mul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  exact fun x hx => congrArg f (max_eq_right (le_of_lt hx))

theorem unscale2 (t : I) (f : I → I → ℝ) :
    (∫ x, ∫ y, f (max t x) (max t y) ∂ProbabilityTheory.cond volume (Ioi t)
      ∂ProbabilityTheory.cond volume (Ioi t)) =
      (1-(t:ℝ))⁻¹^2 * square t f := by
  simp_rw [unscale t (f (max t _)), integral_const_mul]
  rw [unscale t (fun x => ∫ y in Ioi t, f x y)]
  unfold square
  ring

theorem unscale3 (t : I) (f : I → I → I → ℝ) :
    (∫ x, ∫ y, ∫ z, f (max t x) (max t y) (max t z)
      ∂ProbabilityTheory.cond volume (Ioi t) ∂ProbabilityTheory.cond volume (Ioi t)
      ∂ProbabilityTheory.cond volume (Ioi t)) =
      (1-(t:ℝ))⁻¹^3 * cube t f := by
  simp_rw [unscale2 t (f (max t _)), integral_const_mul]
  rw [unscale t (fun x => square t (f x))]
  unfold square cube
  ring

def Ordinary (f : Rule) (t : I) : Prop :=
  square t (fun x y => f (t,x,y)) = 0 ∧
  square t (fun x y => f (x,t,y)) = (1-(t:ℝ))^2 ∧
  square t (fun x y => f (y,x,t)) = 0

/-- Raw shell excess and strictness, without requiring the shell
to be optimal conditional on the other shells. -/
theorem uniform_shell {f : Rule} (hf : Measurable f) (hf' : ∀ p, f p ∈ Icc (0:ℝ) 1)
    (halt : Compressed f) {t : I} (ht : t < 1) :
    (1-(t:ℝ)) * (meanShell f t - (1-(t:ℝ))^2) ≤ 9/8 * overlapShell f t ∧
    ∀ β : ℝ, 9/8 < β * (1-(t:ℝ)) →
      β * overlapShell f t ≤ meanShell f t - (1-(t:ℝ))^2 → Ordinary f t := by
  have hs : 0 < 1-(t:ℝ) := sub_pos.mpr (unitInterval.coe_lt_one.mpr ht)
  let μ : Measure I := ProbabilityTheory.cond volume (Ioi t)
  have : IsProbabilityMeasure μ :=
    ProbabilityTheory.cond_isProbabilityMeasure (by
      rw [unitInterval.volume_Ioi]
      exact (ENNReal.ofReal_pos.mpr hs).ne')
  have h := least_seed_shell μ (j := fun x => max t x) (by fun_prop)
    t (fun x => le_max_left _ _) hf hf' halt
  unfold μ at h
  rw [unscale2 t (fun x y => f (t,x,y)), unscale2 t (fun x y => f (x,t,y)),
    unscale2 t (fun x y => f (y,x,t)), unscale3 t (fun x y z => f (t,x,y)*f (z,t,x)),
    unscale3 t (fun x y z => f (y,x,t)*f (x,t,z))] at h
  unfold meanShell overlapShell
  constructor
  · have hh := h.1
    field_simp at hh
    linarith
  · intro β hk he
    have hh := h.2 _ hk (by
      field_simp
      linarith)
    unfold Ordinary
    obtain ⟨h1,h2,h3⟩ := hh
    field_simp at h1 h2 h3
    exact ⟨by simpa using h1,h2,by simpa using h3⟩
end
end Colouring.Sharp
