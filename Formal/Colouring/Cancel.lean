module

public import Mathlib

@[expose] public section


namespace Colouring
namespace Cancel
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Symmetric cancellative three-uniform edge relation. -/
structure Family (V : Type*) where
  edge : V → V → V → Prop
  swap : ∀ {a b c}, edge a b c → edge b a c
  rotate : ∀ {a b c}, edge a b c → edge b c a
  ne : ∀ {a b c}, edge a b c → a ≠ b
  cancel : ∀ {a b c d}, edge a b c → edge a b d → c ≠ d → ∀ x, ¬edge c d x

variable (H : Family V)
noncomputable def link (a b : V) : Finset V := by
  classical exact univ.filter (H.edge a b)

@[simp] theorem mem_link (a b c : V) : c ∈ link H a b ↔ H.edge a b c := by
  classical simp [link]

noncomputable def triples : Finset (V × V × V) := by
  classical exact univ.filter fun t => H.edge t.1 t.2.1 t.2.2

@[simp] theorem mem_triples (a b c : V) : (a,b,c) ∈ triples H ↔ H.edge a b c := by
  classical simp [triples]

noncomputable def shadow : Finset (V × V) := by
  classical exact univ.filter fun p => (link H p.1 p.2).Nonempty

@[simp] theorem mem_shadow (x y : V) :
    (x,y) ∈ shadow H ↔ ∃ z, H.edge x y z := by
  classical simp [shadow,Finset.Nonempty]

noncomputable abbrev d (a b : V) := (link H a b).card

theorem fiber (w : V → V → Nat) :
    (∑ e ∈ triples H, w e.1 e.2.1) = ∑ p : V × V, d H p.1 p.2 * w p.1 p.2 := by
  classical
  simp only [triples, Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  change (∑ c : V, if H.edge a b c then w a b else 0) = _
  rw [← Finset.sum_filter]
  simp [d, link]

theorem rotate_sum (w : V → V → V → Nat) :
    (∑ p ∈ triples H, w p.1 p.2.1 p.2.2) =
    ∑ p ∈ triples H, w p.2.1 p.2.2 p.1 := by
  classical
  apply Finset.sum_bij (fun p _ => (p.2.2,p.1,p.2.1))
  · rintro ⟨a,b,c⟩ h
    exact (mem_triples ..).2 (H.rotate (H.rotate ((mem_triples ..).1 h)))
  · rintro ⟨a,b,c⟩ _ ⟨a',b',c'⟩ _ h
    simpa [Prod.ext_iff, and_comm, and_left_comm, and_assoc] using h
  · rintro ⟨a,b,c⟩ h
    exact ⟨(b,c,a), (mem_triples ..).2 (H.rotate ((mem_triples ..).1 h)), rfl⟩
  · intros; rfl

theorem link_disjoint {a b c : V} (h : H.edge a b c) :
    Disjoint (link H a b) (link H b c) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hx' := (mem_link ..).mp hx
  have hy' := (mem_link ..).mp hy
  exact H.cancel h hx' (H.ne (H.rotate hy')) b (H.rotate hy')

theorem square_shadow {a b : V} :
    Disjoint (link H a b ×ˢ link H a b) (shadow H) := by
  apply Finset.disjoint_left.mpr
  rintro ⟨x,y⟩ hxy hS
  obtain ⟨z,hz⟩ := (mem_shadow ..).1 hS
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
  exact H.cancel ((mem_link ..).1 hx) ((mem_link ..).1 hy) (H.ne hz) z hz



theorem shadow_sums (k : Nat) (hk : k ≠ 0) :
    (∑ p ∈ shadow H, (d H p.1 p.2)^k) = ∑ p : V × V, (d H p.1 p.2)^k := by
  classical
  apply Finset.sum_subset (Finset.subset_univ _)
  rintro ⟨x,y⟩ _ h
  have he : link H x y = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨z,hz⟩
    exact h ((mem_shadow ..).2 ⟨z,(mem_link ..).1 hz⟩)
  simp [d, he,hk]

theorem shadow_cauchy :
    (triples H).card^2 ≤ (shadow H).card * (∑ p : V × V, d H p.1 p.2 ^ 2) := by
  classical
  have one := fiber H (fun _ _ => 1)
  simp at one
  have first := shadow_sums H 1 (by decide)
  simp only [pow_one] at first
  rw [one, ← first, ← shadow_sums H 2 (by decide)]
  exact sq_sum_le_card_mul_sum_sq

def cyclicWeight (w : V → V → Nat) (p : V × V × V) :=
  w p.1 p.2.1 + w p.2.1 p.2.2 + w p.2.2 p.1

theorem weight_sum :
    ∑ p ∈ triples H, cyclicWeight (d H) p = 3 * ∑ p : V × V, (d H p.1 p.2)^2 := by
  classical
  have h₁ := rotate_sum H (fun a b _ => d H a b)
  have h₂ := rotate_sum H (fun _ b c => d H b c)
  have hf := fiber H (d H)
  simp only [← sq] at hf
  simp only [cyclicWeight,Finset.sum_add_distrib]
  omega

private theorem cover {α : Type*} [Fintype α] [DecidableEq α] (A B C S : Finset α)
    (ab : Disjoint A B) (bc : Disjoint B C) (ca : Disjoint C A)
    (as' : Disjoint A S) (bs' : Disjoint B S) (cs' : Disjoint C S) :
    A.card+B.card+C.card+S.card ≤ Fintype.card α := by
  have h := Finset.card_le_univ (((A ∪ B) ∪ C) ∪ S)
  rwa [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨as',bs'⟩,cs'⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨ca.symm,bc⟩),
    Finset.card_union_of_disjoint ab] at h

theorem local_shadow {a b c : V} (h : H.edge a b c) :
    (d H a b)^2 + (d H b c)^2 + (d H c a)^2 + (shadow H).card ≤ (Fintype.card V)^2 ∧
    d H a b + d H b c + d H c a ≤ Fintype.card V := by
  classical
  let A := link H a b
  let B := link H b c
  let C := link H c a
  have ab := link_disjoint H h
  have bc := link_disjoint H (H.rotate h)
  have ca := link_disjoint H (H.rotate (H.rotate h))
  constructor
  · have hs := cover (A ×ˢ A) (B ×ˢ B) (C ×ˢ C) (shadow H)
        (Finset.disjoint_product.mpr (Or.inl ab)) (Finset.disjoint_product.mpr (Or.inl bc))
        (Finset.disjoint_product.mpr (Or.inl ca)) (square_shadow H) (square_shadow H) (square_shadow H)
    simpa [A,B,C,d,pow_two] using hs
  · have hs := cover A B C ∅ ab bc ca (by simp) (by simp) (by simp)
    simpa [A,B,C,d] using hs



private theorem arithmetic (T m n a b c Q : ℕ) (pos : 0<T)
    (cauchy : T^2 ≤ m*Q) (weighted : 3*Q ≤ T*(a+b+c))
    (missing : a^2+b^2+c^2+m ≤ n^2) : 9*T ≤ 2*n^3 := by
  have lower : 3*T ≤ m*(a+b+c) := by
    refine Nat.le_of_mul_le_mul_right ?_ pos
    calc
      3 * T * T = 3 * T^2 := by ring
      _ ≤ 3 * (m*Q) := by gcongr
      _ = m * (3*Q) := by ring
      _ ≤ m * (T*(a+b+c)) := by gcongr
      _ = _ := by ring
  zify at lower missing ⊢
  let S : ℤ := a+b+c
  have hs : 0 ≤ S := by dsimp [S]; positivity
  have hn : 0 ≤ (n:ℤ) := by positivity
  change 3 * (T:ℤ) ≤ m*S at lower
  have hull : 3*(m:ℤ) + S^2 ≤ 3*(n:ℤ)^2 := by
    dsimp [S]
    nlinarith only [missing, sq_nonneg ((a:ℤ)-b), sq_nonneg ((b:ℤ)-c), sq_nonneg ((c:ℤ)-a)]
  have scale := mul_le_mul_of_nonneg_right hull hs
  have cub := mul_nonneg (sq_nonneg ((n:ℤ)-S)) (show (0:ℤ) ≤ 2*n+S by omega)
  nlinarith only [lower,scale,cub]

/-- A symmetric ordered triple census counts each unordered edge six times. -/
theorem ordered_bound : 9*(triples H).card ≤ 2*(Fintype.card V)^3 := by
  classical
  by_cases hn : (triples H).Nonempty
  · obtain ⟨⟨a,b,c⟩,habc,hmax⟩ :=
      Finset.exists_max_image (triples H) (cyclicWeight (d H)) hn
    have hc := (local_shadow H ((mem_triples ..).1 habc)).1
    have hw := Finset.sum_le_sum hmax
    simp only [Finset.sum_const, nsmul_eq_mul] at hw
    rw [weight_sum] at hw
    exact arithmetic _ _ _ _ _ _ _ (Finset.card_pos.mpr hn)
      (shadow_cauchy H) hw hc
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]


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

private theorem reorder_inj [LinearOrder V] {i j : Fin 6} {p q : V × V × V}
    (hp : p.1 < p.2.1 ∧ p.2.1 < p.2.2) (hq : q.1 < q.2.1 ∧ q.2.1 < q.2.2)
    (he : reorder i p = reorder j q) : i=j ∧ p=q := by
  rcases p with ⟨a,b,c⟩
  rcases q with ⟨x,y,z⟩
  change a < b ∧ b < c at hp
  change x < y ∧ y < z at hq
  fin_cases i <;> fin_cases j <;> simp [reorder, Prod.ext_iff] at he ⊢ <;> grind

/-- The classical cancellative bound, expressed for increasing representatives. -/
theorem increasing_bound [LinearOrder V] :
    27*((triples H).filter (fun t => t.1<t.2.1 ∧ t.2.1<t.2.2)).card ≤ (Fintype.card V)^3 := by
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
  change 27*E.card ≤ _
  have hb := ordered_bound H
  omega

#print axioms increasing_bound

end Cancel
end Colouring
