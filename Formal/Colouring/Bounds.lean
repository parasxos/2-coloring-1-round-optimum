module

public import Colouring.Orbit

@[expose] public section


namespace Colouring
noncomputable section
open Finset
variable {n : ℕ}

private def eqRank (a b : Fin n) : ℝ := if a = b then 1 else 0
private def repetitions : Quad n := fun a b c d =>
  eqRank a b + eqRank a c + eqRank a d + eqRank b c + eqRank b d + eqRank c d

private theorem eqRank_comm (a b : Fin n) : eqRank a b = eqRank b a := by
  by_cases h : a = b
  · subst b; rfl
  · simp [eqRank, h, Ne.symm h]

private theorem repSwap0 (a b c d : Fin n) : repetitions a b c d = repetitions b a c d := by
  simp only [repetitions, eqRank_comm a b]
  ring

private theorem repSwap1 (a b c d : Fin n) : repetitions a b c d = repetitions a c b d := by
  simp only [repetitions, eqRank_comm b c]
  ring

private theorem repSwap2 (a b c d : Fin n) : repetitions a b c d = repetitions a b d c := by
  simp only [repetitions, eqRank_comm c d]
  ring

private theorem inc_interval (a b c d : Fin n) :
    orbitSum inc4 a b c d ≤ 1 ∧ 1 ≤ orbitSum inc4 a b c d + repetitions a b c d := by
  let P := fun a b c d : Fin n =>
    orbitSum inc4 a b c d ≤ 1 ∧ 1 ≤ orbitSum inc4 a b c d + repetitions a b c d
  apply by_sorting P _ _ _ _ a b c d
  · intro w x y z h; simpa only [P, ← swap0 inc4 w x y z, ← repSwap0 w x y z] using h
  · intro w x y z h; simpa only [P, ← swap1 inc4 w x y z, ← repSwap1 w x y z] using h
  · intro w x y z h; simpa only [P, ← swap2 inc4 w x y z, ← repSwap2 w x y z] using h
  · intro w x y z wx xy yz
    dsimp only [P]
    rw [orbit_on_sorted w x y z wx xy yz inc4 (by intro i j k l h; simp [inc4,h])]
    have positive (a b : Fin n) : 0 ≤ eqRank a b := by unfold eqRank; split <;> norm_num
    have h1 := positive w x
    have h2 := positive w y
    have h3 := positive w z
    have h4 := positive x y
    have h5 := positive x z
    have h6 := positive y z
    unfold repetitions
    by_cases h : chain4 w x y z
    · simp only [inc4,ite_eq_left h]; constructor <;> linarith
    · simp only [inc4,ite_eq_right h]; constructor
      · norm_num
      · have cases_eq : w = x ∨ x = y ∨ y = z := by unfold chain4 at h; omega
        rcases cases_eq with e|e|e
        · have hh : eqRank w x = 1 := ite_eq_left e; linarith
        · have hh : eqRank x y = 1 := ite_eq_left e; linarith
        · have hh : eqRank y z = 1 := ite_eq_left e; linarith

private theorem total_repetitions : total (@repetitions n) = 6 * (n:ℝ)^3 := by
  unfold repetitions
  simp only [total_add]
  simp [total, eqRank, Finset.sum_ite_eq]
  ring

theorem inc_upper {n : ℕ} : 24 * total (@inc4 n) ≤ (n:ℝ)^4 := by
  rw [← total_orbit, ← total_one]
  exact total_le (fun a b c d => (inc_interval a b c d).1)

theorem inc_lower {n : ℕ} : (n:ℝ)^4 - 6*(n:ℝ)^3 ≤ 24 * total (@inc4 n) := by
  have h := total_le (q := fun (_ _ _ _ : Fin n) => 1)
    (r := fun a b c d => orbitSum inc4 a b c d + repetitions a b c d)
    (fun a b c d => (inc_interval a b c d).2)
  rw [total_one, total_add (orbitSum inc4) repetitions, total_orbit, total_repetitions] at h
  linarith

end
end Colouring
