module

public import Colouring.Quad

@[expose] public section


namespace Colouring
noncomputable section
variable {n : ℕ}

def orbitSum (q : Quad n) : Quad n := fun a b c d =>
  q a b c d +
  q a b d c +
  q a c b d +
  q a c d b +
  q a d b c +
  q a d c b +
  q b a c d +
  q b a d c +
  q b c a d +
  q b c d a +
  q b d a c +
  q b d c a +
  q c a b d +
  q c a d b +
  q c b a d +
  q c b d a +
  q c d a b +
  q c d b a +
  q d a b c +
  q d a c b +
  q d b a c +
  q d b c a +
  q d c a b +
  q d c b a

set_option maxHeartbeats 1000000

theorem total_orbit (q : Quad n) : total (orbitSum q) = 24 * total q := by
  unfold orbitSum
  simp only [total_add]
  have habdc : total (fun a b c d => q a b d c) = total q :=
    total_map q (fun ⟨a,b,c,d⟩ => (a,b,d,c)) (fun ⟨a,b,c,d⟩ => (a,b,d,c))
      (by intro x; rfl) (by intro x; rfl)
  have hacbd : total (fun a b c d => q a c b d) = total q :=
    total_map q (fun ⟨a,b,c,d⟩ => (a,c,b,d)) (fun ⟨a,b,c,d⟩ => (a,c,b,d))
      (by intro x; rfl) (by intro x; rfl)
  have hacdb : total (fun a b c d => q a c d b) = total q :=
    total_map q (fun ⟨a,b,c,d⟩ => (a,c,d,b)) (fun ⟨a,b,c,d⟩ => (a,d,b,c))
      (by intro x; rfl) (by intro x; rfl)
  have hadbc : total (fun a b c d => q a d b c) = total q :=
    total_map q (fun ⟨a,b,c,d⟩ => (a,d,b,c)) (fun ⟨a,b,c,d⟩ => (a,c,d,b))
      (by intro x; rfl) (by intro x; rfl)
  have hadcb : total (fun a b c d => q a d c b) = total q :=
    total_map q (fun ⟨a,b,c,d⟩ => (a,d,c,b)) (fun ⟨a,b,c,d⟩ => (a,d,c,b))
      (by intro x; rfl) (by intro x; rfl)
  have hbacd : total (fun a b c d => q b a c d) = total q :=
    total_map q (fun ⟨a,b,c,d⟩ => (b,a,c,d)) (fun ⟨a,b,c,d⟩ => (b,a,c,d))
      (by intro x; rfl) (by intro x; rfl)
  have hbadc : total (fun a b c d => q b a d c) = total q :=
    total_map q (fun ⟨a,b,c,d⟩ => (b,a,d,c)) (fun ⟨a,b,c,d⟩ => (b,a,d,c))
      (by intro x; rfl) (by intro x; rfl)
  have hbcad : total (fun a b c d => q b c a d) = total q :=
    total_map q (fun ⟨a,b,c,d⟩ => (b,c,a,d)) (fun ⟨a,b,c,d⟩ => (c,a,b,d))
      (by intro x; rfl) (by intro x; rfl)
  have hbcda : total (fun a b c d => q b c d a) = total q :=
    total_map q (fun ⟨a,b,c,d⟩ => (b,c,d,a)) (fun ⟨a,b,c,d⟩ => (d,a,b,c))
      (by intro x; rfl) (by intro x; rfl)
  have hbdac : total (fun a b c d => q b d a c) = total q :=
    total_map q (fun ⟨a,b,c,d⟩ => (b,d,a,c)) (fun ⟨a,b,c,d⟩ => (c,a,d,b))
      (by intro x; rfl) (by intro x; rfl)
  have hbdca : total (fun a b c d => q b d c a) = total q :=
    total_map q (fun ⟨a,b,c,d⟩ => (b,d,c,a)) (fun ⟨a,b,c,d⟩ => (d,a,c,b))
      (by intro x; rfl) (by intro x; rfl)
  have hcabd : total (fun a b c d => q c a b d) = total q :=
    total_map q (fun ⟨a,b,c,d⟩ => (c,a,b,d)) (fun ⟨a,b,c,d⟩ => (b,c,a,d))
      (by intro x; rfl) (by intro x; rfl)
  have hcadb : total (fun a b c d => q c a d b) = total q :=
    total_map q (fun ⟨a,b,c,d⟩ => (c,a,d,b)) (fun ⟨a,b,c,d⟩ => (b,d,a,c))
      (by intro x; rfl) (by intro x; rfl)
  have hcbad : total (fun a b c d => q c b a d) = total q :=
    total_map q (fun ⟨a,b,c,d⟩ => (c,b,a,d)) (fun ⟨a,b,c,d⟩ => (c,b,a,d))
      (by intro x; rfl) (by intro x; rfl)
  have hcbda : total (fun a b c d => q c b d a) = total q :=
    total_map q (fun ⟨a,b,c,d⟩ => (c,b,d,a)) (fun ⟨a,b,c,d⟩ => (d,b,a,c))
      (by intro x; rfl) (by intro x; rfl)
  have hcdab : total (fun a b c d => q c d a b) = total q :=
    total_map q (fun ⟨a,b,c,d⟩ => (c,d,a,b)) (fun ⟨a,b,c,d⟩ => (c,d,a,b))
      (by intro x; rfl) (by intro x; rfl)
  have hcdba : total (fun a b c d => q c d b a) = total q :=
    total_map q (fun ⟨a,b,c,d⟩ => (c,d,b,a)) (fun ⟨a,b,c,d⟩ => (d,c,a,b))
      (by intro x; rfl) (by intro x; rfl)
  have hdabc : total (fun a b c d => q d a b c) = total q :=
    total_map q (fun ⟨a,b,c,d⟩ => (d,a,b,c)) (fun ⟨a,b,c,d⟩ => (b,c,d,a))
      (by intro x; rfl) (by intro x; rfl)
  have hdacb : total (fun a b c d => q d a c b) = total q :=
    total_map q (fun ⟨a,b,c,d⟩ => (d,a,c,b)) (fun ⟨a,b,c,d⟩ => (b,d,c,a))
      (by intro x; rfl) (by intro x; rfl)
  have hdbac : total (fun a b c d => q d b a c) = total q :=
    total_map q (fun ⟨a,b,c,d⟩ => (d,b,a,c)) (fun ⟨a,b,c,d⟩ => (c,b,d,a))
      (by intro x; rfl) (by intro x; rfl)
  have hdbca : total (fun a b c d => q d b c a) = total q :=
    total_map q (fun ⟨a,b,c,d⟩ => (d,b,c,a)) (fun ⟨a,b,c,d⟩ => (d,b,c,a))
      (by intro x; rfl) (by intro x; rfl)
  have hdcab : total (fun a b c d => q d c a b) = total q :=
    total_map q (fun ⟨a,b,c,d⟩ => (d,c,a,b)) (fun ⟨a,b,c,d⟩ => (c,d,b,a))
      (by intro x; rfl) (by intro x; rfl)
  have hdcba : total (fun a b c d => q d c b a) = total q :=
    total_map q (fun ⟨a,b,c,d⟩ => (d,c,b,a)) (fun ⟨a,b,c,d⟩ => (d,c,b,a))
      (by intro x; rfl) (by intro x; rfl)
  rw [habdc, hacbd, hacdb, hadbc, hadcb, hbacd, hbadc, hbcad, hbcda, hbdac, hbdca, hcabd, hcadb, hcbad, hcbda, hcdab, hcdba, hdabc, hdacb, hdbac, hdbca, hdcab, hdcba]
  ring

theorem swap0 (q : Quad n) (a b c d : Fin n) :
    orbitSum q a b c d = orbitSum q b a c d := by
  unfold orbitSum
  ac_rfl

theorem swap1 (q : Quad n) (a b c d : Fin n) :
    orbitSum q a b c d = orbitSum q a c b d := by
  unfold orbitSum
  ac_rfl

theorem swap2 (q : Quad n) (a b c d : Fin n) :
    orbitSum q a b c d = orbitSum q a b d c := by
  unfold orbitSum
  ac_rfl

theorem by_sorting (P : Fin n → Fin n → Fin n → Fin n → Prop)
    (s₁ : ∀ a b c d, P b a c d → P a b c d)
    (s₂ : ∀ a b c d, P a c b d → P a b c d)
    (s₃ : ∀ a b c d, P a b d c → P a b c d)
    (sorted : ∀ a b c d, a ≤ b → b ≤ c → c ≤ d → P a b c d)
    (a b c d : Fin n) : P a b c d := by
  have insert : ∀ x y z t, x ≤ y → y ≤ z → P x y z t := by
    intro x y z t xy yz
    rcases le_total z t with zt | tz
    · exact sorted _ _ _ _ xy yz zt
    apply s₃
    rcases le_total y t with yt | ty
    · exact sorted _ _ _ _ xy yt tz
    apply s₂
    rcases le_total x t with xt | tx
    · exact sorted _ _ _ _ xt ty yz
    exact s₁ _ _ _ _ (sorted _ _ _ _ tx xy yz)
  have pair : ∀ x y z, x ≤ y → P x y z d := by
    intro x y z xy
    rcases le_total y z with yz | zy
    · exact insert _ _ _ _ xy yz
    apply s₂
    rcases le_total x z with xz | zx
    · exact insert _ _ _ _ xz zy
    exact s₁ _ _ _ _ (insert _ _ _ _ zx xy)
  rcases le_total a b with ab | ba
  · exact pair _ _ _ ab
  exact s₁ _ _ _ _ (pair _ _ _ ba)

theorem orbit_on_sorted (a b c d : Fin n) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (q : Quad n) (hq : ∀ w x y z, ¬ chain4 w x y z → q w x y z = 0) :
    orbitSum q a b c d = q a b c d := by
  have h₁ : ∀ w x y z, x ≤ w → q w x y z = 0 := fun _ _ _ _ h => hq _ _ _ _ (fun t => (not_lt_of_ge h) t.1)
  have h₂ : ∀ w x y z, y ≤ x → q w x y z = 0 := fun _ _ _ _ h => hq _ _ _ _ (fun t => (not_lt_of_ge h) t.2.1)
  have h₃ : ∀ w x y z, z ≤ y → q w x y z = 0 := fun _ _ _ _ h => hq _ _ _ _ (fun t => (not_lt_of_ge h) t.2.2)
  unfold orbitSum
  rw [h₃ a b d c cd, add_zero]
  rw [h₂ a c b d bc, add_zero]
  rw [h₃ a c d b (bc.trans cd), add_zero]
  rw [h₂ a d b c (bc.trans cd), add_zero]
  rw [h₂ a d c b cd, add_zero]
  rw [h₁ b a c d ab, add_zero]
  rw [h₁ b a d c ab, add_zero]
  rw [h₂ b c a d (ab.trans bc), add_zero]
  rw [h₃ b c d a (ab.trans (bc.trans cd)), add_zero]
  rw [h₂ b d a c (ab.trans (bc.trans cd)), add_zero]
  rw [h₂ b d c a cd, add_zero]
  rw [h₁ c a b d (ab.trans bc), add_zero]
  rw [h₁ c a d b (ab.trans bc), add_zero]
  rw [h₁ c b a d bc, add_zero]
  rw [h₁ c b d a bc, add_zero]
  rw [h₂ c d a b (ab.trans (bc.trans cd)), add_zero]
  rw [h₂ c d b a (bc.trans cd), add_zero]
  rw [h₁ d a b c (ab.trans (bc.trans cd)), add_zero]
  rw [h₁ d a c b (ab.trans (bc.trans cd)), add_zero]
  rw [h₁ d b a c (bc.trans cd), add_zero]
  rw [h₁ d b c a (bc.trans cd), add_zero]
  rw [h₁ d c a b cd, add_zero]
  rw [h₁ d c b a cd, add_zero]
end
end Colouring
