module

public import Colouring.Quad

@[expose] public section


namespace Colouring
noncomputable section
variable {n : ℕ}

def outgoing (f : Rule n) : Quad n := fun a b c d =>
  agree (f a b c) (f b c d) - agree (base f a b c) (f b c d)
def incoming (f : Rule n) : Quad n := fun a b c d =>
  agree (f a b c) (f b c d) - agree (f a b c) (base f b c d)

/-- Whenever two neighbouring windows both change, their baseline colours
are opposite. The sum of one-site gains then overestimates the joint gain. -/
theorem marginal_bound (f : Rule n) :
    total (pairCost (base f)) + (total (incoming f) + total (outgoing f)) ≤ cost f := by
  rw [← total_add, ← total_add]
  change _ ≤ total (pairCost f)
  apply total_le
  intro a b c d
  simp only [pairCost, incoming, outgoing, base]
  split_ifs with h i j k <;> first | omega | (cases f a b c <;> cases f b c d <;> norm_num [agree])

theorem cross_nonneg (f : Rule n) (a b c d : Fin n) : 0 ≤ cross f a b c d := by
  unfold cross rise
  split_ifs <;> norm_num

theorem flip_bound (x x₀ y z : Bool) (L H : ℝ)
    (hl : 0 ≤ L) (hh : 0 ≤ H)
    (hmin : x₀ = true → x = false → y = true → z = true → L = 1)
    (hmax : x₀ = false → x = true → y = false → z = false → H = 1) :
    0 - 2 * (L + H) ≤
    (agree y x - agree y x₀) + (agree x z - agree x₀ z) := by
  cases x <;> cases x₀ <;> cases y <;> cases z <;> norm_num [agree] at * <;> linarith

/-- Pair the left extension by d with the right extension by its reflection.
If changing an extremum saves both edges, monotonicity orders the four
arguments and the saving is charged to a single crossing on a folded shell. -/
theorem flip_at (f : Rule n) (hf : Alt f) (a b c d : Fin n) :
    0 - 2 * (cross f b c d.rev a.rev + cross (dual f) b.rev c.rev d a) ≤
      incoming f d a b c + outgoing f a b c d.rev := by
  apply flip_bound _ _ _ _ _ _ (cross_nonneg ..) (cross_nonneg ..)
  · intro hb hx hy hz
    have hab : b < a ∧ b < c := by
      by_contra ht
      simp [base, ht, hx] at hb
    have had : a < d := by
      by_contra! h
      have hh := hf h hab.1.le hab.2.le
      simp [hy,hx] at hh
      exact absurd hh (by decide)
    have hcd : c < d.rev := by
      by_contra! h
      have hh := hf hab.1.le hab.2.le h
      simp [hz,hx] at hh
      exact absurd hh (by decide)
    simp [cross, chain4, hab.1, hab.2, had, hcd, rise, dual, hy, hz]
  · intro hb hx hy hz
    have hab : a < b ∧ c < b := by
      by_contra ht
      simp [base, ht, hx] at hb
    have had : d < a := by
      by_contra! h
      have hh := hf h hab.1.le hab.2.le
      simp [hy,hx] at hh
      exact absurd hh (by decide)
    have hcd : d.rev < c := by
      by_contra! h
      have hh := hf hab.1.le hab.2.le h
      simp [hz,hx] at hh
      exact absurd hh (by decide)
    have hdc : c.rev < d := by simpa using (Fin.rev_lt_rev.mpr hcd)
    simp [cross, chain4, hab.1, hab.2, had, hdc, rise, dual, hy, hz]

set_option maxHeartbeats 2000000 in
theorem loss_bound (f : Rule n) (hf : Alt f) :
    total (pairCost (base f)) - 2 * (total (cross f) + total (cross (dual f))) ≤ cost f := by
  let L : Quad n := fun a b c d => cross f b c d.rev a.rev
  let R : Quad n := fun a b c d => cross (dual f) b.rev c.rev d a
  let I : Quad n := fun a b c d => incoming f d a b c
  let O : Quad n := fun a b c d => outgoing f a b c d.rev
  have H : total (fun a b c d => 0 - 2 * (L a b c d + R a b c d)) ≤
      total (fun a b c d => I a b c d + O a b c d) :=
    total_le (flip_at f hf)
  have i : total (fun a b c d => incoming f d a b c) = total (incoming f) :=
    total_map (incoming f) (fun ⟨a,b,c,d⟩ => (d,a,b,c)) (fun ⟨a,b,c,d⟩ => (b,c,d,a))
      (by intro x; rfl) (by intro x; rfl)
  have o : total (fun a b c d => outgoing f a b c d.rev) = total (outgoing f) :=
    total_map (outgoing f) (fun ⟨a,b,c,d⟩ => (a,b,c,d.rev)) (fun ⟨a,b,c,d⟩ => (a,b,c,d.rev))
      (by rintro ⟨a,b,c,d⟩; simp) (by rintro ⟨a,b,c,d⟩; simp)
  have l : total (fun a b c d => cross f b c d.rev a.rev) = total (cross f) :=
    total_map (cross f) (fun ⟨a,b,c,d⟩ => (b,c,d.rev,a.rev)) (fun ⟨a,b,c,d⟩ => (d.rev,a,b,c.rev))
      (by rintro ⟨a,b,c,d⟩; simp) (by rintro ⟨a,b,c,d⟩; simp)
  have h : total (fun a b c d => cross (dual f) b.rev c.rev d a) = total (cross (dual f)) :=
    total_map (cross (dual f)) (fun ⟨a,b,c,d⟩ => (b.rev,c.rev,d,a)) (fun ⟨a,b,c,d⟩ => (d,a.rev,b.rev,c))
      (by rintro ⟨a,b,c,d⟩; simp) (by rintro ⟨a,b,c,d⟩; simp)
  have z : total (fun (_ _ _ _ : Fin n) => 0) = 0 := by simp [total]
  change total I = _ at i
  change total O = _ at o
  change total L = _ at l
  change total R = _ at h
  rw [total_sub, total_mul 2, total_add L R, total_add I O, l, h, i, o, z] at H
  rw [sub_eq_add_neg, ← zero_sub (2 * _)]
  exact le_trans (add_le_add_right H _) (marginal_bound f)
end
end Colouring
