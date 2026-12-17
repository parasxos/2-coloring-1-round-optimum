module

public import Mathlib

@[expose] public section


namespace Colouring
abbrev Rule (n : ℕ) := Fin n → Fin n → Fin n → Bool

noncomputable def cost {n : ℕ} (f : Rule n) : ℝ :=
  ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
    if f a b c = f b c d then (1:ℝ) else 0

def Alt {n : ℕ} (f : Rule n) : Prop :=
  ∀ ⦃a b c x y z : Fin n⦄, a ≤ x → y ≤ b → c ≤ z → f a b c ≤ f x y z
end Colouring
