module

public import Colouring.Fold
public import Colouring.Reward

@[expose] public section


namespace Colouring
set_option maxHeartbeats 1500000
noncomputable section
open Classical
variable {n : ℕ}

/-- The sum counts 0→1 transitions around u,v,w,!x,!y,!z.
Only a completely alternating cycle can have three. -/
theorem six_bits (u v w x y z : Bool) :
    (rise u v + rise v w) + (rise (!x) (!y) + rise (!y) (!z)) +
    (rise (!z) u + rise w (!x)) ≤
    2 + (if ∃ s : Bool, u = s ∧ v = !s ∧ w = s ∧ x = s ∧ y = !s ∧ z = s
          then (1:ℝ) else 0) := by
  cases u <;> cases v <;> cases w <;> cases x <;> cases y <;> cases z <;>
    norm_num [rise, Bool.exists_bool]

def bonus (f : Rule n) : Quad n := fun a b c d => if reward f a b c d then 1 else 0

theorem six_bound (f : Rule n) :
    total (internal f) + total (internal (dual f)) +
      (total (cross f) + total (cross (dual f))) ≤
      2 * total (@shell4 n) + total (bonus f) := by
  rw [← total_add, ← total_add, ← total_add, ← total_mul, ← total_add]
  apply total_le
  intro a b c d
  by_cases h : chain4 a b c d ∧ d < a.rev
  · have H := six_bits (f a b c) (f b c d) (f c d a.rev)
      (f a.rev b.rev c.rev) (f b.rev c.rev d.rev) (f c.rev d.rev a)
    simpa [internal, shell4, cross, bonus, reward, h, h.1.1, h.1.2.1, h.1.2.2, h.2, dual] using H
  · have h' : ¬reward f a b c d :=
      fun hr => h ⟨⟨hr.1,hr.2.1,hr.2.2.1⟩,hr.2.2.2.1⟩
    simp [internal, shell4, cross, bonus, h, h']
end
end Colouring
