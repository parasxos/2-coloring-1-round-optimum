module

public import Colouring.Common

@[expose] public section


namespace Colouring
namespace Compression
open Finset

private def count {n : ℕ} (f : Fin n → Bool) : ℕ :=
  (univ.filter (fun i => f i = true)).card

private theorem count_le {n} (f : Fin n → Bool) : count f ≤ n := by
  simpa [count] using (card_le_card (filter_subset (fun i => f i = true) (univ : Finset (Fin n))))

private theorem count_mono {n} {f g : Fin n → Bool} (h : ∀ i, f i ≤ g i) :
    count f ≤ count g := by
  apply card_le_card
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  exact Bool.le_iff_imp.mp (h i) hi

private def up {n} (f : Fin n → Bool) (i : Fin n) : Bool :=
  decide (n - count f ≤ i.val)
private def down {n} (f : Fin n → Bool) (i : Fin n) : Bool :=
  decide (i.val < count f)

private theorem count_down {n} (f : Fin n → Bool) : count (down f) = count f := by
  have h := count_le f
  unfold count
  change (univ.filter (fun i : Fin n => down f i = true)).card = count f
  by_cases hk : count f < n
  · let k : Fin n := ⟨count f, hk⟩
    have e : univ.filter (fun i : Fin n => down f i = true) = Iio k := by
      ext i
      simp [down, k, Fin.lt_def]
    rw [e, Fin.card_Iio]
  · have eq : count f = n := by omega
    have e : univ.filter (fun i : Fin n => down f i = true) = univ := by
      ext i
      simp [down, eq]
    simp [e, eq]

private theorem count_up {n} (f : Fin n → Bool) : count (up f) = count f := by
  have h := count_le f
  change (univ.filter (fun i : Fin n => up f i = true)).card = count f
  by_cases hk : n - count f < n
  · let k : Fin n := ⟨n-count f,hk⟩
    have e : univ.filter (fun i : Fin n => up f i = true) = Ici k := by
      ext i
      simp [up, k, Fin.le_def]
    rw [e, Fin.card_Ici]
    dsimp [k]
    omega
  · have eq : count f = 0 := by omega
    have e : univ.filter (fun i : Fin n => up f i = true) = ∅ := by
      ext i
      simp [up, eq]
    simp [e, eq]

private def bit (b : Bool) : ℝ := if b = true then 1 else 0
private def eqCost (u v : Bool) : ℝ := if u = v then 1 else 0

private theorem sum_bit {n} (f : Fin n → Bool) : ∑ i, bit (f i) = (count f : ℝ) := by
  simp [bit, count, Finset.sum_boole]

private theorem low {n} (f g : Fin n → Bool) :
    ∑ i, (1 - bit (f i) - bit (g i)) ≤ ∑ i, eqCost (f i) (g i) := by
  apply sum_le_sum
  intro i _
  cases f i <;> cases g i <;> norm_num [bit, eqCost]

private theorem high {n} (f g : Fin n → Bool) :
    ∑ i, (bit (f i) + bit (g i) - 1) ≤ ∑ i, eqCost (f i) (g i) := by
  apply sum_le_sum
  intro i _
  cases f i <;> cases g i <;> norm_num [bit, eqCost]

private theorem sort_pair {n} (f g : Fin n → Bool) :
    ∑ i, eqCost (up f i) (down g i) ≤ ∑ i, eqCost (f i) (g i) := by
  by_cases h : count f + count g ≤ n
  · calc
      _ = ∑ i, (1 - bit (up f i) - bit (down g i)) := by
        apply sum_congr rfl
        intro i _
        by_cases a : n-count f ≤ i.val <;> by_cases b : i.val < count g
        · omega
        all_goals simp [a,b,up,down,bit,eqCost]
      _ = ∑ i, (1 - bit (f i) - bit (g i)) := by
        simp only [sum_sub_distrib, sum_bit, count_up, count_down]
      _ ≤ _ := low f g
  · calc
      _ = ∑ i, (bit (up f i) + bit (down g i) - 1) := by
        apply sum_congr rfl
        intro i _
        by_cases a : n-count f ≤ i.val <;> by_cases b : i.val < count g
        all_goals first | omega | simp [a,b,up,down,bit,eqCost]
      _ = ∑ i, (bit (f i) + bit (g i) - 1) := by
        simp only [sum_add_distrib, sum_sub_distrib, sum_bit, count_up, count_down]
      _ ≤ _ := high f g


private theorem eqCost_comm (x y : Bool) : eqCost x y = eqCost y x := by
  cases x <;> cases y <;> rfl

private theorem up_const {n} (f : Fin n → Bool) (v : Bool) :
    ∑ i, eqCost (up f i) v = ∑ i, eqCost (f i) v := by
  cases v
  · have h (x : Bool) : eqCost x false = 1 - bit x := by
      cases x <;> norm_num [eqCost, bit]
    simp only [h, sum_sub_distrib, sum_bit, count_up]
  · have h (x : Bool) : eqCost x true = bit x := by cases x <;> rfl
    simp only [h, sum_bit, count_up]

private theorem up_mono {n} {f g : Fin n → Bool} (h : ∀ i, f i ≤ g i)
    {x y : Fin n} (xy : x ≤ y) : up f x ≤ up g y := by
  have hc := count_mono h
  have hxy : x.val ≤ y.val := xy
  rw [Bool.le_iff_imp]
  simp only [up, decide_eq_true_eq]
  omega

private theorem down_mono {n} {f g : Fin n → Bool} (h : ∀ i, f i ≤ g i)
    {x y : Fin n} (yx : y ≤ x) : down f x ≤ down g y := by
  have hc := count_mono h
  have hyx : y.val ≤ x.val := yx
  rw [Bool.le_iff_imp]
  simp only [down, decide_eq_true_eq]
  omega

private def first {n} (f : Rule n) : Rule n :=
  fun a b c => up (fun i => f i b c) a
private def middle {n} (f : Rule n) : Rule n :=
  fun a b c => down (fun i => first f a i c) b
private def last {n} (f : Rule n) : Rule n :=
  fun a b c => up (fun i => middle f a b i) c

private theorem alt_last {n} (f : Rule n) : Alt (last f) := by
  intro a b c x y z ax yb cz
  apply up_mono _ cz
  intro i
  apply down_mono _ yb
  intro j
  apply up_mono _ ax
  intro k
  exact le_rfl

private theorem rotate3 {n} (v : Fin n → Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, ∑ k, v i j k) = ∑ j, ∑ k, ∑ i, v i j k := by
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]

private theorem rotate4 {n} (v : Fin n → Fin n → Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, v i j k l) = ∑ j, ∑ k, ∑ l, ∑ i, v i j k l := by
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  exact rotate3 (fun i k l => v i j k l)

private def pairCost {n} (f g : Rule n) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, eqCost (f a b c) (g b c d)

private theorem step1 {n} (f : Rule n) : pairCost (first f) f = pairCost f f := by
  unfold pairCost
  rw [rotate4 (fun a b c d => eqCost (first f a b c) (f b c d)),
      rotate4 (fun a b c d => eqCost (f a b c) (f b c d))]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro d _
  exact up_const (fun i => f i b c) (f b c d)

private theorem step2 {n} (f : Rule n) : pairCost (middle f) (first f) ≤ pairCost (first f) f := by
  unfold pairCost
  apply sum_le_sum
  intro a _
  rw [rotate3 (fun b c d => eqCost (middle f a b c) (first f b c d)),
      rotate3 (fun b c d => eqCost (first f a b c) (f b c d))]
  apply sum_le_sum
  intro c _
  apply sum_le_sum
  intro d _
  simp only [eqCost_comm (middle f a _ c) _, eqCost_comm (first f a _ c) _]
  exact sort_pair (fun i => f i c d) (fun i => first f a i c)

private theorem step3 {n} (f : Rule n) :
    pairCost (last f) (middle f) ≤ pairCost (middle f) (first f) := by
  unfold pairCost
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro b _
  rw [sum_comm (f := fun c d => eqCost (last f a b c) (middle f b c d)),
      sum_comm (f := fun c d => eqCost (middle f a b c) (first f b c d))]
  apply sum_le_sum
  intro d _
  exact sort_pair (fun i => middle f a b i) (fun i => first f b i d)

private theorem step4 {n} (f : Rule n) :
    pairCost (last f) (last f) = pairCost (last f) (middle f) := by
  unfold pairCost
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  simp only [eqCost_comm (last f a b c) _]
  exact up_const (fun i => middle f b c i) (last f a b c)

end Compression

theorem finite_compression {n : ℕ} (f : Rule n) :
    ∃ g : Rule n, Alt g ∧ cost g ≤ cost f := by
  exact ⟨Compression.last f, Compression.alt_last f,
    (Compression.step4 f).le.trans ((Compression.step3 f).trans
      ((Compression.step2 f).trans (Compression.step1 f).le))⟩

end Colouring
