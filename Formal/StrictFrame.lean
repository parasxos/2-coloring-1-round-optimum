module

public import StrictOrder
public import Colouring.Reward

@[expose] public section


namespace Colouring.Strict
open Finset Cancel
open scoped Classical
noncomputable section
variable {n k : ℕ} {f : Rule n} {l : Fin n}

def twin (f : Rule n) (x y z : Fin n) (s : Bool) : Prop :=
  f x y z = s ∧ f x.rev y.rev z.rev = s

theorem compareBits (hf : Alt f) {a b c x y z : Fin n} {s t : Bool}
    (hs : twin f a b c s) (ht : twin f x y z t)
    (hax : a ≤ x) (hyb : y ≤ b) (hcz : c ≤ z) : s = t := by
  apply le_antisymm
  · rw [← hs.1, ← ht.1]
    exact hf hax hyb hcz
  · rw [← hs.2, ← ht.2]
    exact hf (by simpa using hax) (by simpa using hyb) (by simpa using hcz)

theorem bits {a b c : Fin n} (h : reward f l a b c) :
    ∃ s : Bool, twin f l a b s ∧ twin f a b c (!s) ∧ twin f b c l.rev s := by
  obtain ⟨_,_,_,_,s,h1,h2,h3,h4,h5,h6⟩ := h
  exact ⟨s,⟨h1,h4⟩,⟨h2,h5⟩,⟨h3,by simpa using h6⟩⟩

abbrev Vert (l : Fin n) := {a : Fin n // l < a ∧ a < l.rev}
def rank (x : Vert l) : ℕ := x.val.val

theorem shellSize (l : Fin n) : Fintype.card (Vert l) = l.rev.val - (l.val+1) := by
  rw [Fintype.card_subtype]
  have e : (univ.filter fun i : Fin n => l < i ∧ i < l.rev) = Ioo l l.rev := by ext; simp
  rw [e,Fin.card_Ioo]
  omega

theorem orderedShell (hf : Alt f) (hl : l < l.rev) :
    Ordered (shellFamily f hf l) rank (l.val+1) l.rev.val := by
  let H := shellFamily f hf l
  have sort {a b c : Vert l} (hab : rank a < rank b) (hbc : rank b < rank c)
      (e : H.edge a b c) : reward f l a.val b.val c.val :=
    (shellFamily_edge_iff f hf l a b c hab hbc).mp e
  constructor
  · intro x y he; exact Subtype.ext (Fin.ext he)
  · intro x; exact ⟨x.property.1,x.property.2⟩
  · rw [shellSize]; omega
  · intro a b c d ab bc cd e e'
    have r := sort ab (bc.trans cd) e
    have r' := sort bc cd (H.swap e')
    obtain ⟨s,_,m,w⟩ := bits r
    obtain ⟨t,u,_,w'⟩ := bits r'
    have eq := compareBits hf w w' (le_of_lt (show b.val < c.val from bc)) le_rfl le_rfl
    have ne := compareBits hf u m a.property.1.le le_rfl (le_of_lt (show c.val < d.val from cd))
    cases s <;> cases t <;> contradiction
  · intro a b c d ab bc cd e e'
    have r := sort ab bc (H.swap e)
    have r' := sort (ab.trans bc) cd (H.rotate e')
    obtain ⟨s,u,_,w⟩ := bits r
    obtain ⟨t,u',m',_⟩ := bits r'
    have eq := compareBits hf u u' le_rfl le_rfl (le_of_lt (show b.val < c.val from bc))
    have ne := compareBits hf m' w (le_of_lt (show a.val < b.val from ab)) le_rfl d.property.2.le
    cases s <;> cases t <;> contradiction

def Corners (f : Rule n) (l : Fin n) (k a b c d : ℕ) : Prop :=
  (∃ x y z, reward f l x y z ∧ x.val < a+11*k ∧ c ≤ y.val+11*k ∧ z.val < c+11*k) ∧
  (∃ x y z, reward f l x y z ∧ b ≤ x.val+11*k ∧ y.val < b+11*k ∧ d ≤ z.val+11*k)

structure Frame (f : Rule n) (l : Fin n) (k : ℕ) where
  i : ℕ
  j : ℕ
  m : ℕ
  li : l.val+1 ≤ i
  ij : i ≤ j
  jm : j ≤ m
  mu : m ≤ l.rev.val
  lenB : 3*i+l.rev.val ≤ 3*j+(l.val+1)+50*k ∧ 3*j+(l.val+1) ≤ 3*i+l.rev.val+50*k
  lenC : 3*j+l.rev.val ≤ 3*m+(l.val+1)+50*k ∧ 3*m+(l.val+1) ≤ 3*j+l.rev.val+50*k
  left : l.val+1+11*k ≤ i → Corners f l k (l.val+1) i j m
  right : m+11*k ≤ l.rev.val → Corners f l k i j m l.rev.val

private theorem strips (hr : Function.Injective (@rank n l)) {A : Finset (Vert l)} {a b : ℕ}
    (le : a+11*k ≤ b) (full : b ≤ a + (slice rank A a b).card + 10*k) :
    k ≤ (slice rank A a (a+11*k)).card ∧ k ≤ (slice rank A (b-11*k) b).card := by
  have pa := cnt_diff (r:=rank) (S:=A) (show a ≤ b by omega)
  have pb := cnt_diff (r:=rank) (S:=A) le
  have pc := cnt_diff (r:=rank) (S:=A) (show a ≤ a+11*k by omega)
  have pd := cnt_diff (r:=rank) (S:=A) (show a ≤ b-11*k by omega)
  have pe := cnt_diff (r:=rank) (S:=A) (Nat.sub_le b (11*k))
  have wf := width (S:=A) hr le
  have wg := width (S:=A) hr (show a ≤ b-11*k by omega)
  omega

private theorem corners (hf : Alt f) (o : Ordered (shellFamily f hf l) rank (l.val+1) l.rev.val)
    (h : Dense (shellFamily f hf l) k) {A B C : Finset (Vert l)} {a b c d : ℕ}
    (p : Partition (shellFamily f hf l) k A B C)
    (ab : a+11*k ≤ b) (bc : b+11*k ≤ c) (cd : c+11*k ≤ d)
    (fa : b ≤ a + (slice rank A a b).card + 10*k)
    (fb : c ≤ b + (slice rank B b c).card + 10*k)
    (fc : d ≤ c + (slice rank C c d).card + 10*k) :
    Corners f l k a b c d := by
  obtain ⟨al,ar⟩ := strips o.inj ab fa
  obtain ⟨bl,br⟩ := strips o.inj bc fb
  obtain ⟨cl,cr⟩ := strips o.inj cd fc
  constructor
  · obtain ⟨x,hx,y,hy,z,hz,e⟩ := p.one h (sub_slice ..) (sub_slice ..) (sub_slice ..) al br cl
    simp only [mem_slice,rank] at hx hy hz
    exact ⟨x.val,y.val,z.val,(shellFamily_edge_iff f hf l x y z
      (show x.val < y.val by omega) (show y.val < z.val by omega)).mp e, by omega,by omega,by omega⟩
  · obtain ⟨x,hx,y,hy,z,hz,e⟩ := p.one h (sub_slice ..) (sub_slice ..) (sub_slice ..) ar bl cr
    simp only [mem_slice,rank] at hx hy hz
    exact ⟨x.val,y.val,z.val,(shellFamily_edge_iff f hf l x y z
      (show x.val < y.val by omega) (show y.val < z.val by omega)).mp e, by omega,by omega,by omega⟩

theorem frame (hf : Alt f) (hl : l < l.rev) (h : Dense (shellFamily f hf l) k)
    (g : Large (shellFamily f hf l) k) : Nonempty (Frame f l k) := by
  have o := orderedShell hf hl
  obtain ⟨w⟩ := layout o h g
  have sb := w.lenB
  have sc := w.lenC
  have sz := o.size
  unfold Large at g
  have bc : w.i + 11*k ≤ w.j := by omega
  have cd : w.j + 11*k ≤ w.m := by omega
  exact ⟨w.i,w.j,w.m,w.li,w.ij,w.jm,w.mu,sb,sc,
    fun le => corners hf o h w.p le bc cd w.fullL w.fullB w.fullC,
    fun le => corners hf o h w.p.rotate bc cd le w.fullB w.fullC w.fullR⟩

end
end Colouring.Strict
