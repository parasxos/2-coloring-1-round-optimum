module

public import Colouring.Reward

@[expose] public section


namespace Colouring
open Finset
open scoped Classical
noncomputable section

/-- Count a reward on ambient triples by injecting its support into the
    increasing representatives of a cancellative family on the shell. -/
theorem reward_bound_from_family {n : ℕ} (f : Rule n) (l : Fin n)
    (H : Cancel.Family {a : Fin n // l < a ∧ a < l.rev})
    (he : ∀ a b c, a < b → b < c → (H.edge a b c ↔ reward f l a.val b.val c.val)) :
    (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, if reward f l a b c then (1:ℝ) else 0)
      ≤ ((Finset.univ.filter fun i : Fin n => l < i ∧ i < l.rev).card : ℝ)^3/27 := by
  classical
  let V := {a : Fin n // l < a ∧ a < l.rev}
  let source := (univ : Finset (Fin n × Fin n × Fin n)).filter fun t =>
    reward f l t.1 t.2.1 t.2.2
  let target := (Cancel.triples H).filter fun t => t.1<t.2.1 ∧ t.2.1<t.2.2
  have mk (p : ↥source) :
      ∃ q ∈ target, q.1.val=p.val.1 ∧ q.2.1.val=p.val.2.1 ∧ q.2.2.val=p.val.2.2 := by
    rcases p with ⟨⟨a,b,c⟩,hp⟩
    have hr : reward f l a b c := (Finset.mem_filter.mp hp).2
    have ord : l<a ∧ a<b ∧ b<c ∧ c<l.rev := ⟨hr.1,hr.2.1,hr.2.2.1,hr.2.2.2.1⟩
    let x : V := ⟨a,ord.1,lt_trans ord.2.1 (lt_trans ord.2.2.1 ord.2.2.2)⟩
    let y : V := ⟨b,lt_trans ord.1 ord.2.1,lt_trans ord.2.2.1 ord.2.2.2⟩
    let z : V := ⟨c,lt_trans ord.1 (lt_trans ord.2.1 ord.2.2.1),ord.2.2.2⟩
    have xy : x < y := ord.2.1
    have yz : y < z := ord.2.2.1
    exact ⟨(x,y,z), Finset.mem_filter.mpr ⟨(Cancel.mem_triples ..).2
      ((he x y z xy yz).2 hr), xy,yz⟩,rfl,rfl,rfl⟩
  choose g hmem hg using mk
  let inj : ↥source → ↥target := fun p => ⟨g p,hmem p⟩
  have hi : Function.Injective inj := by
    intro x y heq
    have eq : g x = g y := congrArg Subtype.val heq
    apply Subtype.ext
    apply Prod.ext
    · simpa only [← (hg x).1, ← (hg y).1, eq]
    · apply Prod.ext
      · simpa only [← (hg x).2.1, ← (hg y).2.1, eq]
      · simpa only [← (hg x).2.2, ← (hg y).2.2, eq]
  have hc : source.card ≤ target.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective inj hi
  have hcount :
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, if reward f l a b c then (1:ℝ) else 0) =
      (source.card:ℝ) := by
    have eq : (∑ p : Fin n × Fin n × Fin n, if reward f l p.1 p.2.1 p.2.2 then (1:ℝ) else 0)
        = (source.card:ℝ) := by
      rw [← Finset.sum_filter]
      simp [source]
    simpa only [Fintype.sum_prod_type] using eq
  have hsize := Cancel.increasing_bound H
  change 27*target.card ≤ Fintype.card V ^ 3 at hsize
  have hn : Fintype.card V = (univ.filter fun i : Fin n => l < i ∧ i < l.rev).card :=
    Fintype.card_subtype _
  rw [hn] at hsize
  have hnum := (Nat.mul_le_mul_left 27 hc).trans hsize
  rw [hcount,le_div_iff₀ (by norm_num : (0:ℝ)<27),mul_comm]
  exact_mod_cast hnum

theorem reward_bound {n : ℕ} (f : Rule n) (hf : Alt f) (l : Fin n) :
    (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, if reward f l a b c then (1:ℝ) else 0)
      ≤ ((Finset.univ.filter fun i : Fin n => l < i ∧ i < l.rev).card : ℝ)^3/27 :=
  reward_bound_from_family f l (shellFamily f hf l) (shellFamily_edge_iff f hf l)

#print axioms reward_bound
end
end Colouring
