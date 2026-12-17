module

public import Colouring.Quad

@[expose] public section


namespace Colouring
noncomputable section
open Finset
variable {n : ℕ}

theorem shell_half_le : 2 * total (@shell4 n) ≤ total (@inc4 n) := by
  let t : Four n → Four n := fun p => (p.2.2.2.rev,p.1,p.2.1,p.2.2.1)
  let u : Four n → Four n := fun p => (p.2.1,p.2.2.1,p.2.2.2,p.1.rev)
  have he : total (fun a b c d : Fin n => shell4 d.rev a b c) = total (@shell4 n) := by
    exact total_map shell4 t u (by intro p; simp [t,u])
      (by intro p; simp [t,u])
  have h := total_le (q := fun a b c d : Fin n => shell4 a b c d + shell4 d.rev a b c)
    (r := inc4) (by
      intro a b c d
      by_cases A : chain4 a b c d ∧ d < a.rev
      · have B : ¬ (chain4 d.rev a b c ∧ c < d.rev.rev) := by
          intro h
          exact (lt_asymm A.2) (Fin.rev_lt_iff.mp h.1.1)
        simp only [shell4, inc4, ite_eq_left A, ite_eq_right B, ite_eq_left A.1, add_zero, le_refl]
      · by_cases B : chain4 d.rev a b c ∧ c < d.rev.rev
        · have hs : chain4 a b c d := ⟨B.1.2.1, B.1.2.2, by simpa using B.2⟩
          simp only [shell4, inc4, ite_eq_right A, ite_eq_left B, ite_eq_left hs, zero_add, le_refl]
        · simp only [shell4,inc4,ite_eq_right A,ite_eq_right B,zero_add]
          split <;> norm_num)
  rw [total_add shell4 (fun a b c d : Fin n => shell4 d.rev a b c), he] at h
  linarith

private def bin (a i : Fin n) : ℝ := if a < i ∧ i < a.rev then 1 else 0
private def hit (x y : Fin n) : ℝ := if x = y then 1 else 0

private theorem upper_point (a b c d : Fin n) :
    bin a b * bin a c * bin a d ≤
    shell4 a b c d + shell4 a b d c + shell4 a c b d + shell4 a c d b +
    shell4 a d b c + shell4 a d c b + hit b c + hit c d + hit b d := by
  have pos (i j k : Fin n) : 0 ≤ shell4 a i j k := by unfold shell4; split <;> norm_num
  have hp (i j : Fin n) : 0 ≤ hit i j := by unfold hit; split <;> norm_num
  have h1 := pos b c d
  have h2 := pos b d c
  have h3 := pos c b d
  have h4 := pos c d b
  have h5 := pos d b c
  have h6 := pos d c b
  have h7 := hp b c
  have h8 := hp c d
  have h9 := hp b d
  by_cases hb : a < b ∧ b < a.rev
  · by_cases hc : a < c ∧ c < a.rev
    · by_cases hd : a < d ∧ d < a.rev
      · simp only [bin, ite_eq_left hb, ite_eq_left hc, ite_eq_left hd, one_mul]
        have alternatives :
            (chain4 a b c d ∧ d < a.rev) ∨ (chain4 a b d c ∧ c < a.rev) ∨
            (chain4 a c b d ∧ d < a.rev) ∨ (chain4 a c d b ∧ b < a.rev) ∨
            (chain4 a d b c ∧ c < a.rev) ∨ (chain4 a d c b ∧ b < a.rev) ∨
            b=c ∨ c=d ∨ b=d := by unfold chain4; omega
        rcases alternatives with h|h|h|h|h|h|h|h|h
        all_goals first
          | have hh : shell4 a _ _ _ = 1 := ite_eq_left h; linarith only [hh,h1,h2,h3,h4,h5,h6,h7,h8,h9]
          | have hh : hit _ _ = 1 := ite_eq_left h; linarith only [hh,h1,h2,h3,h4,h5,h6,h7,h8,h9]
      · simp only [bin, ite_eq_right hd, mul_zero]; linarith
    · simp only [bin, ite_eq_right hc, mul_zero, zero_mul]; linarith
  · simp only [bin, ite_eq_right hb, zero_mul]; linarith

private theorem total_swapBC (q : Quad n) :
    total (fun a b c d => q a c b d) = total q :=
  total_map q (fun p => (p.1,p.2.2.1,p.2.1,p.2.2.2))
    (fun p => (p.1,p.2.2.1,p.2.1,p.2.2.2)) (fun _ => rfl) (fun _ => rfl)

private theorem total_swapCD (q : Quad n) :
    total (fun a b c d => q a b d c) = total q :=
  total_map q (fun p => (p.1,p.2.1,p.2.2.2,p.2.2.1))
    (fun p => (p.1,p.2.1,p.2.2.2,p.2.2.1)) (fun _ => rfl) (fun _ => rfl)

private theorem total_swapBD (q : Quad n) :
    total (fun a b c d => q a d c b) = total q :=
  total_map q (fun p => (p.1,p.2.2.2,p.2.2.1,p.2.1))
    (fun p => (p.1,p.2.2.2,p.2.2.1,p.2.1)) (fun _ => rfl) (fun _ => rfl)

private theorem total_cycleBCD (q : Quad n) :
    total (fun a b c d => q a c d b) = total q :=
  total_map q (fun p => (p.1,p.2.2.1,p.2.2.2,p.2.1))
    (fun p => (p.1,p.2.2.2,p.2.1,p.2.2.1)) (fun _ => rfl) (fun _ => rfl)

private theorem total_cycleBDC (q : Quad n) :
    total (fun a b c d => q a d b c) = total q :=
  total_map q (fun p => (p.1,p.2.2.2,p.2.1,p.2.2.1))
    (fun p => (p.1,p.2.2.1,p.2.2.2,p.2.1)) (fun _ => rfl) (fun _ => rfl)

theorem shell_cube_le :
    (∑ a : Fin n, (((univ.filter fun i : Fin n => a < i ∧ i < a.rev).card : ℝ)^3))
      ≤ 6 * total (@shell4 n) + 3 * (n:ℝ)^3 := by
  have card_eq (a : Fin n) :
      ((univ.filter (fun i : Fin n => a < i ∧ i < a.rev)).card : ℝ) = ∑ i, bin a i := by
    simp [bin, Finset.sum_boole]
  have lhs : (∑ a : Fin n, (((univ.filter fun i : Fin n => a < i ∧ i < a.rev).card : ℝ)^3)) =
      total (fun a b c d : Fin n => bin a b * bin a c * bin a d) := by
    unfold total
    apply sum_congr rfl
    intro a _
    rw [card_eq]
    simp only [pow_succ, pow_zero, one_mul, sum_mul, mul_sum]
    repeat' refine sum_congr rfl (fun _ _ => ?_)
    ring
  have h := total_le (@upper_point n)
  simp only [total_add] at h
  have h7 : total (fun (_ : Fin n) b c (_ : Fin n) => hit b c) = (n:ℝ)^3 := by
    simp [total,hit,Finset.sum_ite_eq]
    ring
  have h8 : total (fun (_ : Fin n) (_ : Fin n) c d => hit c d) = (n:ℝ)^3 := by
    simp [total,hit,Finset.sum_ite_eq]
    ring
  have h9 : total (fun (_ : Fin n) b (_ : Fin n) d => hit b d) = (n:ℝ)^3 := by
    simp [total,hit,Finset.sum_ite_eq]
    ring
  rw [total_swapBC shell4, total_swapCD shell4, total_swapBD shell4,
    total_cycleBCD shell4, total_cycleBDC shell4,h7,h8,h9] at h
  rw [lhs]
  linarith

end
end Colouring
