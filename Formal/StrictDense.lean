module

public import StrictStar

@[expose] public section


namespace Colouring.Strict
open Finset Cancel
open scoped Classical
noncomputable section

private theorem arithmetic {n k t a b c u miss : ℕ} (_hk : 0 < k) (nk : n ≤ 100000*k)
    (ht : 10^40 * (2*n^3) < 10^40 * (9*t) + k^3)
    (ca : Close n k a) (cb : Close n k b) (cc : Close n k c)
    (hu : a+b+c+u = n) (hupp : t+miss ≤ 6*a*b*c+3*u*n*n) :
    2*miss < k^3 := by
  unfold Close at ca cb cc
  have lu : 10^15*u ≤ k := by omega
  have cub : (3*10^15*a)*(3*10^15*b)*(3*10^15*c) ≤ (10^15*n+k)^3 := by
    rw [pow_succ (10^15*n+k) 2, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul ca.2 cb.2) cc.2
  have e₁ : k*n*n ≤ k*(100000*k)*(100000*k) := by gcongr
  have e₂ : k*k*n ≤ k*k*(100000*k) := by gcongr
  have e₃ := Nat.mul_le_mul_right (n*n) lu
  nlinarith only [ht,cub,e₁,e₂,e₃,hupp,show 0 ≤ k^3 by omega]

variable {V : Type*} [Fintype V] [DecidableEq V]
def Independent (H : Family V) (A : Finset V) : Prop :=
  ∀ ⦃x y z⦄, x ∈ A → y ∈ A → H.edge x y z → False

def box (A B C : Finset V) := A ×ˢ (B ×ˢ C)
omit [Fintype V] [DecidableEq V] in
@[simp] theorem box_card (A B C : Finset V) :
    (box A B C).card = A.card * B.card * C.card := by simp [box, mul_assoc]

structure Partition (H : Family V) (k : ℕ) (A B C : Finset V) : Prop where
  ab : Disjoint A B
  bc : Disjoint B C
  ca : Disjoint C A
  ia : Independent H A
  ib : Independent H B
  ic : Independent H C
  sa : Close (Fintype.card V) k A.card
  sb : Close (Fintype.card V) k B.card
  sc : Close (Fintype.card V) k C.card

structure Dense (H : Family V) (k : ℕ) : Prop where
  hk : 0 < k
  kn : k ≤ Fintype.card V
  nk : Fintype.card V ≤ 100000*k
  tight : 10^40 * (2*(Fintype.card V)^3) < 10^40 * (9*(triples H).card) + k^3

variable {H : Family V} {k : ℕ} {A B C : Finset V}

omit [DecidableEq V] in
theorem Partition.rotate (h : Partition H k A B C) : Partition H k B C A :=
  ⟨h.bc,h.ca,h.ab,h.ib,h.ic,h.ia,h.sb,h.sc,h.sa⟩
omit [DecidableEq V] in
theorem Partition.swap (h : Partition H k A B C) : Partition H k B A C :=
  ⟨h.ab.symm,h.ca.symm,h.bc.symm,h.ib,h.ia,h.ic,h.sb,h.sa,h.sc⟩

theorem Dense.partition (h : Dense H k) : ∃ A B C, Partition H k A B C := by
  obtain ⟨a,b,c,e,sa,sb,sc⟩ := anchor H h.hk h.kn h.tight
  have ii (x y : V) : Independent H (link H x y) := by
    intro u v w hu hv he
    exact H.cancel ((mem_link ..).mp hu) ((mem_link ..).mp hv) (H.ne he) w he
  exact ⟨_,_,_,link_disjoint H e,link_disjoint H (H.rotate e),
    link_disjoint H (H.rotate (H.rotate e)),ii ..,ii ..,ii ..,sa,sb,sc⟩

set_option maxHeartbeats 800000 in
theorem Partition.missing (p : Partition H k A B C) (h : Dense H k) :
    2*(box A B C \ triples H).card < k^3 := by
  let U := (A ∪ B ∪ C)ᶜ
  let T := triples H
  let M := box A B C \ T
  have hu : A.card+B.card+C.card+U.card = Fintype.card V := by
    have hu := Finset.card_add_card_compl (A ∪ B ∪ C)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨p.ca.symm,p.bc⟩),
        card_union_of_disjoint p.ab] at hu
    exact hu
  let R := box A B C ∪ box A C B ∪ box B C A ∪ box B A C ∪ box C A B ∪ box C B A ∪
    box U univ univ ∪ box univ U univ ∪ box univ univ U
  have cover : T ∪ M ⊆ R := by
    rintro ⟨x,y,z⟩ hxyz
    rcases mem_union.mp hxyz with he|hm
    · have h₁ := (mem_triples ..).mp he
      have h₂ := H.rotate h₁
      have h₃ := H.rotate h₂
      have tri (v : V) : v ∈ A ∨ v ∈ B ∨ v ∈ C ∨ v ∈ U := by
        simp only [U,mem_compl,mem_union]; tauto
      have ila := p.ia
      have ilb := p.ib
      have ilc := p.ic
      simp only [R,mem_union,box,mem_product,mem_univ,true_and,and_true]
      have xmem := tri x
      have ymem := tri y
      have zmem := tri z
      unfold Independent at ila ilb ilc
      grind
    · have hx : (x,y,z) ∈ box A B C := (mem_sdiff.mp hm).1
      simp only [R,mem_union]
      tauto
  have count : T.card + M.card ≤ 6*A.card*B.card*C.card+3*U.card*Fintype.card V*Fintype.card V := by
    have hr := card_le_card cover
    rw [card_union_of_disjoint (show Disjoint T M from disjoint_sdiff_self_right)] at hr
    refine hr.trans ?_
    dsimp only [R]
    have step {P Q : Finset (V × V × V)} {c : ℕ} (hP : P.card ≤ c) :
        (P ∪ Q).card ≤ c + Q.card :=
      (card_union_le P Q).trans (Nat.add_le_add_right hP _)
    refine (step (step (step (step (step (step (step (step (le_refl _))))))))).trans ?_
    simp only [box_card,card_univ]
    ring_nf; exact le_rfl
  exact arithmetic h.hk h.nk h.tight p.sa p.sb p.sc hu count

/-- Two sets of choices for the first vertex have a common pair in the other classes. -/
theorem Partition.two (p : Partition H k A B C) (h : Dense H k)
    {X X' Y Z : Finset V} (hx : X ⊆ A) (hx' : X' ⊆ A) (hy : Y ⊆ B) (hz : Z ⊆ C)
    (kx : k ≤ X.card) (kx' : k ≤ X'.card) (ky : k ≤ Y.card) (kz : k ≤ Z.card) :
    ∃ x ∈ X, ∃ x' ∈ X', ∃ y ∈ Y, ∃ z ∈ Z, H.edge x y z ∧ H.edge x' y z := by
  let R (S : Finset V) := (Y ×ˢ Z).filter fun yz => ∀ x ∈ S, ¬ H.edge x yz.1 yz.2
  have sm (S : Finset V) (hs : S ⊆ A) (ks : k ≤ S.card) :
      2*(R S).card < Y.card*Z.card := by
    have sub : S ×ˢ R S ⊆ box A B C \ triples H := by
      rintro ⟨x,y,z⟩ he
      simp only [R,mem_product,mem_filter] at he
      exact mem_sdiff.mpr ⟨mem_product.mpr ⟨hs he.1,mem_product.mpr
        ⟨hy he.2.1.1,hz he.2.1.2⟩⟩,fun e => he.2.2 x he.1 ((mem_triples ..).mp e)⟩
    have he := (Nat.mul_le_mul_left 2 (card_le_card sub)).trans_lt (p.missing h)
    rw [card_product] at he
    have h₁ : k^3 ≤ S.card*Y.card*Z.card := by
      rw [pow_succ k 2, sq]; gcongr
    by_contra! h₂
    nlinarith only [he,h₁,Nat.mul_le_mul_left S.card h₂]
  by_contra! hn
  have ht : Y ×ˢ Z ⊆ R X ∪ R X' := by
    rintro ⟨y,z⟩ hyz
    simp only [R,mem_union,mem_filter,hyz,true_and]
    by_cases h₁ : ∀ x ∈ X, ¬H.edge x y z
    · exact Or.inl h₁
    · push Not at h₁
      obtain ⟨x,hx₁,he⟩ := h₁
      exact Or.inr fun x' hx₁' => hn x hx₁ x' hx₁' y (mem_product.mp hyz).1 z (mem_product.mp hyz).2 he
  have hcard := (card_le_card ht).trans (card_union_le _ _)
  rw [card_product] at hcard
  have h₁ := sm X hx kx
  have h₂ := sm X' hx' kx'
  omega

theorem Partition.one (p : Partition H k A B C) (h : Dense H k)
    {X Y Z : Finset V} (hx : X ⊆ A) (hy : Y ⊆ B) (hz : Z ⊆ C)
    (kx : k ≤ X.card) (ky : k ≤ Y.card) (kz : k ≤ Z.card) :
    ∃ x ∈ X, ∃ y ∈ Y, ∃ z ∈ Z, H.edge x y z := by
  obtain ⟨x,hx,_,_,y,hy,z,hz,e,_⟩ := p.two h hx hx hy hz kx kx ky kz
  exact ⟨x,hx,y,hy,z,hz,e⟩

end
end Colouring.Strict
