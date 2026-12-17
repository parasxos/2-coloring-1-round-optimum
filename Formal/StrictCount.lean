module

public import Colouring.Finite
public import StrictFrame

@[expose] public section


/-!
The increasing and ambient counting arguments below are adapted from
Colouring.Cancel and Colouring.RewardCount. We retain the actual edge
count, so any improvement on a shell survives both injections.
-/
namespace Colouring.Strict
open Finset Cancel
open scoped Classical
noncomputable section
section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : Family V)
private def reorder (i : Fin 6) (p : V × V × V) : V × V × V :=
  ![p,(p.2.1,p.2.2,p.1),(p.2.2,p.1,p.2.1),
     (p.2.1,p.1,p.2.2),(p.1,p.2.2,p.2.1),(p.2.2,p.2.1,p.1)] i

private theorem reorder_edge (i : Fin 6) {p : V × V × V} (he : p ∈ triples H) :
    reorder i p ∈ triples H := by
  rcases p with ⟨a,b,c⟩
  have h := (mem_triples ..).mp he
  fin_cases i <;> simp [reorder]
  all_goals first | exact h | exact H.rotate h | exact H.rotate (H.rotate h) |
    exact H.swap h | exact H.rotate (H.swap h) | exact H.rotate (H.rotate (H.swap h))

omit [Fintype V] [DecidableEq V] in
private theorem reorder_inj [LinearOrder V] {i j : Fin 6} {p q : V × V × V}
    (hp : p.1 < p.2.1 ∧ p.2.1 < p.2.2) (hq : q.1 < q.2.1 ∧ q.2.1 < q.2.2)
    (he : reorder i p = reorder j q) : i=j ∧ p=q := by
  rcases p with ⟨a,b,c⟩
  rcases q with ⟨x,y,z⟩
  change a < b ∧ b < c at hp
  change x < y ∧ y < z at hq
  fin_cases i <;> fin_cases j <;> simp [reorder, Prod.ext_iff] at he ⊢ <;> grind

/-- Retain the actual count on the right to account for a deficit. -/
theorem increasing_count [LinearOrder V] :
    6*((triples H).filter (fun t => t.1<t.2.1 ∧ t.2.1<t.2.2)).card ≤ (triples H).card := by
  classical
  let E := (triples H).filter (fun t => t.1<t.2.1 ∧ t.2.1<t.2.2)
  let f : Fin 6 × ↥E → ↥(triples H) := fun ⟨i,p⟩ =>
      ⟨reorder i p.val, reorder_edge H _ (Finset.mem_filter.mp p.property).1⟩
  have hinj : Function.Injective f := by
    rintro ⟨i,p⟩ ⟨j,q⟩ hf
    have h := reorder_inj (Finset.mem_filter.mp p.property).2
      (Finset.mem_filter.mp q.property).2 (congrArg Subtype.val hf)
    exact Prod.ext h.1 (Subtype.ext h.2)
  have hc := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_prod, Fintype.card_fin,Fintype.card_coe] at hc
  exact hc
end

/-- Count a reward on ambient triples by injecting its support into the
    increasing representatives of a cancellative family on the shell. -/
theorem reward_count {n : ℕ} (f : Rule n) (l : Fin n)
    (H : Cancel.Family {a : Fin n // l < a ∧ a < l.rev})
    (he : ∀ a b c, a < b → b < c → (H.edge a b c ↔ reward f l a.val b.val c.val)) :
    6 * (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, if reward f l a b c then (1:ℝ) else 0)
      ≤ ((triples H).card : ℝ) := by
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
    · simp only [← (hg x).1, ← (hg y).1, eq]
    · apply Prod.ext
      · simp only [← (hg x).2.1, ← (hg y).2.1, eq]
      · simp only [← (hg x).2.2, ← (hg y).2.2, eq]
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
  rw [hcount]
  exact_mod_cast (Nat.mul_le_mul_left 6 hc).trans (increasing_count H)

variable {n k : ℕ} {f : Rule n} {l : Fin n}

def deficit (f : Rule n) (l : Fin n) : ℝ :=
  (Fintype.card (Vert l) : ℝ)^3 - 27 * (∑ a, ∑ b, ∑ c, bonus f l a b c)

theorem deficit_nonneg (hf : Alt f) (l : Fin n) : 0 ≤ deficit f l := by
  have h := reward_bound f hf l
  unfold deficit bonus
  rw [show Fintype.card (Vert l) =
    (univ.filter fun i : Fin n => l < i ∧ i < l.rev).card from Fintype.card_subtype _]
  linarith only [h]

theorem smallFrame (hf : Alt f) (hn : n = 100000*k) (hk : 0 < k)
    (hl : l.val < 10000*k) (hs : 2*10^40*deficit f l < (k:ℝ)^3) :
    Nonempty (Frame f l k) := by
  let H := shellFamily f hf l
  have hr : l.rev.val + (l.val+1) = n := by simp [Fin.rev]
  have sz := shellSize l
  unfold Vert at sz
  have g : Large H k := by unfold Large; omega
  apply frame hf (by omega) _ g
  refine ⟨hk,by omega,by omega,?_⟩
  have h := reward_count f l H (shellFamily_edge_iff f hf l)
  have he : (10:ℝ)^40 * (2*(Fintype.card (Vert l):ℝ)^3) <
      10^40 * (9*((triples H).card:ℝ)) + (k:ℝ)^3 := by
    unfold deficit bonus at hs
    linarith only [hs,h]
  exact_mod_cast he

end
end Colouring.Strict
