module

public import StrictDense

@[expose] public section


/-!
Recover an approximate circular order of three classes from forbidden exchanges.
The cuts discard only O(k) vertices. Neither interval convexity of the original
links nor a predetermined ordering of the three classes is required.
-/
namespace Colouring.Strict
open Finset Cancel
open scoped Classical
noncomputable section

variable {V : Type*}
variable (r : V → ℕ)
def cnt (S : Finset V) (i : ℕ) := (S.filter fun x => r x < i).card
def slice (S : Finset V) (i j : ℕ) := S.filter fun x => i ≤ r x ∧ r x < j
variable {r}
@[simp] theorem mem_slice {x : V} {S : Finset V} {i j : ℕ} :
    x ∈ slice r S i j ↔ x ∈ S ∧ i ≤ r x ∧ r x < j := mem_filter

theorem sub_slice (r : V → ℕ) (S : Finset V) (i j : ℕ) : slice r S i j ⊆ S :=
  filter_subset ..

theorem cnt_mono {i j : ℕ} (S : Finset V) (le : i ≤ j) :
    cnt r S i ≤ cnt r S j := by
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_of_lt_of_le (mem_filter.mp hx).2 le⟩

theorem cnt_diff {S : Finset V} {i j : ℕ} (le : i ≤ j) :
    cnt r S i + (slice r S i j).card = cnt r S j := by
  unfold cnt slice
  rw [← card_union_of_disjoint]
  · congr 1; ext x; simp only [mem_union,mem_filter]; grind
  · rw [disjoint_left]; intro x h g; simp only [mem_filter] at h g; omega

theorem width {S : Finset V} {i j : ℕ} (inj : Function.Injective r) (le : i ≤ j) :
    (slice r S i j).card + i ≤ j := by
  have sub : (slice r S i j).image r ⊆ Ico i j := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact mem_Ico.mpr (mem_slice.mp hy).2
  have bound := card_le_card sub
  rw [card_image_of_injective _ inj, Nat.card_Ico] at bound
  omega

variable [Fintype V] {H : Family V} {lo hi k : ℕ}
structure Ordered (H : Family V) (r : V → ℕ) (lo hi : ℕ) : Prop where
  inj : Function.Injective r
  ran : ∀ x, lo ≤ r x ∧ r x < hi
  size : Fintype.card V + lo = hi
  left : ∀ {a b c d}, r a < r b → r b < r c → r c < r d →
    H.edge a b d → H.edge c b d → False
  right : ∀ {a b c d}, r a < r b → r b < r c → r c < r d →
    H.edge b a c → H.edge d a c → False

variable {A B C : Finset V}
theorem Ordered.low (o : Ordered H r lo hi) (S : Finset V) : cnt r S lo = 0 := by
  simp [cnt,fun x => not_lt.mpr (o.ran x).1]
theorem Ordered.high (o : Ordered H r lo hi) (S : Finset V) : cnt r S hi = S.card := by
  simp [cnt,fun x => (o.ran x).2]

theorem Ordered.cut (o : Ordered H r lo hi) (S : Finset V) (h : k ≤ S.card) :
    ∃ i, lo ≤ i ∧ i ≤ hi ∧ cnt r S i = k := by
  have hex : ∃ i, lo ≤ i ∧ k ≤ cnt r S i :=
    ⟨hi,by have := o.size; omega, by rwa [o.high]⟩
  let i := Nat.find hex
  obtain ⟨li,ki⟩ := Nat.find_spec hex
  have iu : i ≤ hi := Nat.find_min' hex ⟨by have := o.size; omega,by rwa [o.high]⟩
  refine ⟨i,li,iu,le_antisymm ?_ ki⟩
  change lo ≤ i at li
  by_cases e : i = lo
  · rw [e,o.low]; omega
  have sm : cnt r S (i-1) < k := by
    by_contra! h'
    have hm : i ≤ i-1 := Nat.find_min' hex ⟨by omega,h'⟩
    omega
  have h₁ := cnt_diff (r := r) (S := S) (Nat.sub_le i 1)
  have h₂ := width (S := S) o.inj (Nat.sub_le i 1)
  omega

def First (r : V → ℕ) (k : ℕ) (A B C : Finset V) (i : ℕ) : Prop :=
  cnt r A i = k ∧ cnt r B i ≤ k ∧ cnt r C i ≤ k

def Large (_H : Family V) (k : ℕ) : Prop := 1000*k ≤ Fintype.card V

theorem enough (g : Large H k) {a : ℕ} (h : Close (Fintype.card V) k a) :
    100*k ≤ a := by unfold Large at g; unfold Close at h; omega

variable [DecidableEq V]
theorem firstCut (o : Ordered H r lo hi) (h : Dense H k) (g : Large H k) :
    ∃ A B C i, Partition H k A B C ∧ lo ≤ i ∧ i ≤ hi ∧ First r k A B C i := by
  obtain ⟨A,B,C,p⟩ := h.partition
  obtain ⟨a,la,ua,ea⟩ := o.cut A (show k ≤ A.card by have := enough g p.sa; omega)
  obtain ⟨b,lb,ub,eb⟩ := o.cut B (show k ≤ B.card by have := enough g p.sb; omega)
  obtain ⟨c,lc,uc,ec⟩ := o.cut C (show k ≤ C.card by have := enough g p.sc; omega)
  rcases show a ≤ b ∧ a ≤ c ∨ b ≤ c ∧ b ≤ a ∨ c ≤ a ∧ c ≤ b by omega with h₁|h₁|h₁
  · exact ⟨A,B,C,a,p,la,ua,ea,(cnt_mono B h₁.1).trans_eq eb,(cnt_mono C h₁.2).trans_eq ec⟩
  · exact ⟨B,C,A,b,p.rotate,lb,ub,eb,(cnt_mono C h₁.1).trans_eq ec,(cnt_mono A h₁.2).trans_eq ea⟩
  · exact ⟨C,A,B,c,p.rotate.rotate,lc,uc,ec,(cnt_mono A h₁.1).trans_eq ea,(cnt_mono B h₁.2).trans_eq eb⟩

theorem secondCut (o : Ordered H r lo hi) (h : Dense H k) (g : Large H k) :
    ∃ A B C i j, Partition H k A B C ∧ lo ≤ i ∧ i ≤ j ∧ j ≤ hi ∧ First r k A B C i ∧
       cnt r B j = 2*k ∧ cnt r C j ≤ 2*k := by
  obtain ⟨A,B,C,i,p,li,ui,f⟩ := firstCut o h g
  obtain ⟨b,lb,ub,eb⟩ := o.cut B (show 2*k ≤ B.card by have := enough g p.sb; omega)
  obtain ⟨c,lc,uc,ec⟩ := o.cut C (show 2*k ≤ C.card by have := enough g p.sc; omega)
  have hk := h.hk
  rcases le_total b c with bc | cb
  · refine ⟨A,B,C,i,b,p,li,?_,ub,f,eb,(cnt_mono C bc).trans_eq ec⟩
    by_contra! he
    have := cnt_mono (r:=r) B he.le; unfold First at f; omega
  · refine ⟨A,C,B,i,c,p.swap.rotate,li,?_,uc,⟨f.1,f.2.2,f.2.1⟩,ec,(cnt_mono B cb).trans_eq eb⟩
    by_contra! he
    have := cnt_mono (r:=r) C he.le; unfold First at f; omega

structure Layout (H : Family V) (r : V → ℕ) (lo hi k : ℕ) where
  A : Finset V
  B : Finset V
  C : Finset V
  i : ℕ
  j : ℕ
  m : ℕ
  p : Partition H k A B C
  li : lo ≤ i
  ij : i ≤ j
  jm : j ≤ m
  mu : m ≤ hi
  lenB : 3*i+hi ≤ 3*j+lo+50*k ∧ 3*j+lo ≤ 3*i+hi+50*k
  lenC : 3*j+hi ≤ 3*m+lo+50*k ∧ 3*m+lo ≤ 3*j+hi+50*k
  fullL : i ≤ lo + (slice r A lo i).card + 10*k
  fullB : j ≤ i + (slice r B i j).card + 10*k
  fullC : m ≤ j + (slice r C j m).card + 10*k
  fullR : hi ≤ m + (slice r A m hi).card + 10*k

set_option maxHeartbeats 600000 in
theorem layout (o : Ordered H r lo hi) (h : Dense H k) (g : Large H k) :
    Nonempty (Layout H r lo hi k) := by
  obtain ⟨A,B,C,u,i,p,lu,ui,iu,f,bi,ci⟩ := secondCut o h g
  have hk := h.hk
  have hc := enough g p.sc
  obtain ⟨j,_,ju,cj⟩ := o.cut C (show 3*k ≤ C.card by omega)
  obtain ⟨m,_,mu,cm⟩ := o.cut C (Nat.sub_le C.card k)
  have ij : i ≤ j := by
    by_contra! h'
    have := cnt_mono (r:=r) C h'.le; omega
  have jm : j ≤ m := by
    by_contra! h'
    have := cnt_mono (r:=r) C h'.le; omega
  have la : k ≤ (slice r A lo u).card := by
    have := cnt_diff (r:=r) (S:=A) lu
    rw [o.low,f.1] at this; omega
  have lb : k ≤ (slice r B u i).card := by
    have := cnt_diff (r:=r) (S:=B) ui
    have := f.2.1; omega
  have lc : k ≤ (slice r C i j).card := by have := cnt_diff (r:=r) (S:=C) ij; omega
  have rc : k ≤ (slice r C m hi).card := by
    have := cnt_diff (r:=r) (S:=C) mu
    rw [o.high] at this; omega
  have tail : (slice r B j hi).card < k := by
    by_contra! he
    obtain ⟨b,hb,d,hd,a,ha,c,hc',e,e'⟩ :=
      p.swap.two h (sub_slice ..) (sub_slice ..) (sub_slice ..) (sub_slice ..) lb he la lc
    simp only [mem_slice] at ha hb hc' hd
    exact o.right (by omega : r a < r b) (by omega) (by omega) e e'
  have gap : (slice r A i m).card < k := by
    by_contra! he
    obtain ⟨a,ha,c,hc',b,hb,d,hd,e,e'⟩ :=
      p.two h (sub_slice ..) (sub_slice ..) (sub_slice ..) (sub_slice ..) la he lb rc
    simp only [mem_slice] at ha hb hc' hd
    exact o.left (by omega : r a < r b) (by omega) (by omega) e e'
  have li := lu.trans ui
  have dl := cnt_diff (r:=r) (S:=A) li
  have dr := cnt_diff (r:=r) (S:=A) mu
  have dg := cnt_diff (r:=r) (S:=A) (ij.trans jm)
  have db := cnt_diff (r:=r) (S:=B) ij
  have dt := cnt_diff (r:=r) (S:=B) ju
  have dc := cnt_diff (r:=r) (S:=C) jm
  rw [o.low] at dl
  rw [o.high] at dr dt
  have wl := width (S:=A) o.inj li
  have wr := width (S:=A) o.inj mu
  have wb := width (S:=B) o.inj ij
  have wc := width (S:=C) o.inj jm
  have sa := p.sa
  have sb := p.sb
  have sc := p.sc
  have sz := o.size
  unfold Close at sa sb sc
  refine ⟨A,B,C,i,j,m,p,li,ij,jm,mu,?_,?_,?_,?_,?_,?_⟩ <;> omega
end
end Colouring.Strict
