module

public import Colouring.Common
public import Colouring.Cancel

@[expose] public section


namespace Colouring

def reward {n : ℕ} (f : Rule n) (l a b c : Fin n) : Prop :=
  l < a ∧ a < b ∧ b < c ∧ c < l.rev ∧ ∃ s : Bool,
  f l a b = s ∧ f a b c = !s ∧ f b c l.rev = s ∧
  f l.rev a.rev b.rev = s ∧ f a.rev b.rev c.rev = !s ∧ f b.rev c.rev l = s

private def paired {n : ℕ} (f : Rule n) (a b c : Fin n) (s : Bool) : Prop :=
  f a b c = s ∧ f a.rev b.rev c.rev = s

private theorem paired_eq {n : ℕ} {f : Rule n} (hf : Alt f) {a b c x y z : Fin n}
    {s t : Bool} (hs : paired f a b c s) (ht : paired f x y z t)
    (hax : a ≤ x) (hyb : y ≤ b) (hcz : c ≤ z) : s = t := by
  apply le_antisymm
  · rw [← hs.1, ← ht.1]
    exact hf hax hyb hcz
  · rw [← hs.2, ← ht.2]
    exact hf (by simpa using hax) (by simpa using hyb) (by simpa using hcz)

private theorem paired_of_reward {n : ℕ} {f : Rule n} {l a b c : Fin n}
    (h : reward f l a b c) :
    l < a ∧ c < l.rev ∧ ∃ s : Bool,
    paired f l a b s ∧ paired f a b c (!s) ∧ paired f b c l.rev s := by
  obtain ⟨hl,_,_,hu,s,h1,h2,h3,h4,h5,h6⟩ := h
  exact ⟨hl,hu,s,⟨h1,h4⟩,⟨h2,h5⟩,⟨h3,by simpa using h6⟩⟩

def symReward {n : ℕ} (f : Rule n) (l a b c : Fin n) : Prop :=
  reward f l a b c ∨ reward f l a c b ∨ reward f l b a c ∨
    reward f l b c a ∨ reward f l c a b ∨ reward f l c b a

theorem sym_swap {n : ℕ} {f : Rule n} {l a b c : Fin n}
    (h : symReward f l a b c) : symReward f l b a c := by
  unfold symReward at *
  tauto

theorem sym_rotate {n : ℕ} {f : Rule n} {l a b c : Fin n}
    (h : symReward f l a b c) : symReward f l b c a := by
  unfold symReward at *
  tauto

theorem sym_ne {n : ℕ} {f : Rule n} {l a b c : Fin n}
    (h : symReward f l a b c) : a ≠ b := by
  unfold symReward at h
  rcases h with h | h | h | h | h | h <;> unfold reward at h <;> omega

private theorem sorted_reward {n : ℕ} {f : Rule n} {l a b c : Fin n}
    (h : symReward f l a b c) (hab : a ≤ b) (hbc : b ≤ c) : reward f l a b c := by
  unfold symReward at h
  rcases h with h | h | h | h | h | h
  · exact h
  all_goals unfold reward at h; omega

-- Local order certificates for two edges sharing a pair and a candidate third edge.
-- There are 30 orders up to interchange of the common vertices and of the two opposite vertices.
private theorem exclude_abcdx {n : ℕ} {f : Rule n} (hf : Alt f) {l a b c d x : Fin n}
    (h0o : a ≤ b) (h1o : b ≤ c) (h2o : c ≤ d) (h3o : d ≤ x)
    (h0 : symReward f l a b c) (h1 : symReward f l a b d) (h2 : symReward f l c d x) : False := by
  obtain ⟨hl0, hu0, s0, w0L, w0M, w0R⟩ := paired_of_reward (sorted_reward h0 (by omega) (by omega))
  obtain ⟨hl1, hu1, s1, w1L, w1M, w1R⟩ := paired_of_reward (sorted_reward h1 (by omega) (by omega))
  obtain ⟨hl2, hu2, s2, w2L, w2M, w2R⟩ := paired_of_reward (sorted_reward h2 (by omega) (by omega))
  have eq0 := paired_eq hf w0L w1L (by omega) (by omega) (by omega)
  have eq1 := paired_eq hf w2L w0R (by omega) (by omega) (by omega)
  have eq2 := paired_eq hf w2L w1M (by omega) (by omega) (by omega)
  cases s0 <;> cases s1 <;> cases s2 <;> contradiction

private theorem exclude_abcxd {n : ℕ} {f : Rule n} (hf : Alt f) {l a b c d x : Fin n}
    (h0o : a ≤ b) (h1o : b ≤ c) (h2o : c ≤ x) (h3o : x ≤ d)
    (h0 : symReward f l a b c) (h1 : symReward f l a b d) (h2 : symReward f l c d x) : False := by
  obtain ⟨hl0, hu0, s0, w0L, w0M, w0R⟩ := paired_of_reward (sorted_reward h0 (by omega) (by omega))
  obtain ⟨hl1, hu1, s1, w1L, w1M, w1R⟩ := paired_of_reward (sorted_reward h1 (by omega) (by omega))
  obtain ⟨hl2, hu2, s2, w2L, w2M, w2R⟩ := paired_of_reward (sorted_reward (sym_swap (sym_rotate (sym_rotate h2))) (by omega) (by omega))
  have eq0 := paired_eq hf w2L w1M (by omega) (by omega) (by omega)
  have eq1 := paired_eq hf w1R w2R (by omega) (by omega) (by omega)
  cases s0 <;> cases s1 <;> cases s2 <;> contradiction

private theorem exclude_abxcd {n : ℕ} {f : Rule n} (hf : Alt f) {l a b c d x : Fin n}
    (h0o : a ≤ b) (h1o : b ≤ x) (h2o : x ≤ c) (h3o : c ≤ d)
    (h0 : symReward f l a b c) (h1 : symReward f l a b d) (h2 : symReward f l c d x) : False := by
  obtain ⟨hl0, hu0, s0, w0L, w0M, w0R⟩ := paired_of_reward (sorted_reward h0 (by omega) (by omega))
  obtain ⟨hl1, hu1, s1, w1L, w1M, w1R⟩ := paired_of_reward (sorted_reward h1 (by omega) (by omega))
  obtain ⟨hl2, hu2, s2, w2L, w2M, w2R⟩ := paired_of_reward (sorted_reward (sym_rotate (sym_rotate h2)) (by omega) (by omega))
  have eq0 := paired_eq hf w2L w1M (by omega) (by omega) (by omega)
  have eq1 := paired_eq hf w1R w2R (by omega) (by omega) (by omega)
  cases s0 <;> cases s1 <;> cases s2 <;> contradiction

private theorem exclude_acbdx {n : ℕ} {f : Rule n} (hf : Alt f) {l a b c d x : Fin n}
    (h0o : a ≤ c) (h1o : c ≤ b) (h2o : b ≤ d) (h3o : d ≤ x)
    (h0 : symReward f l a b c) (h1 : symReward f l a b d) (h2 : symReward f l c d x) : False := by
  obtain ⟨hl0, hu0, s0, w0L, w0M, w0R⟩ := paired_of_reward (sorted_reward (sym_swap (sym_rotate (sym_rotate h0))) (by omega) (by omega))
  obtain ⟨hl1, hu1, s1, w1L, w1M, w1R⟩ := paired_of_reward (sorted_reward h1 (by omega) (by omega))
  obtain ⟨hl2, hu2, s2, w2L, w2M, w2R⟩ := paired_of_reward (sorted_reward h2 (by omega) (by omega))
  have eq0 := paired_eq hf w0L w1L (by omega) (by omega) (by omega)
  have eq1 := paired_eq hf w1M w0R (by omega) (by omega) (by omega)
  cases s0 <;> cases s1 <;> cases s2 <;> contradiction

private theorem exclude_acbxd {n : ℕ} {f : Rule n} (hf : Alt f) {l a b c d x : Fin n}
    (h0o : a ≤ c) (h1o : c ≤ b) (h2o : b ≤ x) (h3o : x ≤ d)
    (h0 : symReward f l a b c) (h1 : symReward f l a b d) (h2 : symReward f l c d x) : False := by
  obtain ⟨hl0, hu0, s0, w0L, w0M, w0R⟩ := paired_of_reward (sorted_reward (sym_swap (sym_rotate (sym_rotate h0))) (by omega) (by omega))
  obtain ⟨hl1, hu1, s1, w1L, w1M, w1R⟩ := paired_of_reward (sorted_reward h1 (by omega) (by omega))
  obtain ⟨hl2, hu2, s2, w2L, w2M, w2R⟩ := paired_of_reward (sorted_reward (sym_swap (sym_rotate (sym_rotate h2))) (by omega) (by omega))
  have eq0 := paired_eq hf w0L w1L (by omega) (by omega) (by omega)
  have eq1 := paired_eq hf w1M w0R (by omega) (by omega) (by omega)
  cases s0 <;> cases s1 <;> cases s2 <;> contradiction

private theorem exclude_acdbx {n : ℕ} {f : Rule n} (hf : Alt f) {l a b c d x : Fin n}
    (h0o : a ≤ c) (h1o : c ≤ d) (h2o : d ≤ b) (h3o : b ≤ x)
    (h0 : symReward f l a b c) (h1 : symReward f l a b d) (h2 : symReward f l c d x) : False := by
  obtain ⟨hl0, hu0, s0, w0L, w0M, w0R⟩ := paired_of_reward (sorted_reward (sym_swap (sym_rotate (sym_rotate h0))) (by omega) (by omega))
  obtain ⟨hl1, hu1, s1, w1L, w1M, w1R⟩ := paired_of_reward (sorted_reward (sym_swap (sym_rotate (sym_rotate h1))) (by omega) (by omega))
  obtain ⟨hl2, hu2, s2, w2L, w2M, w2R⟩ := paired_of_reward (sorted_reward h2 (by omega) (by omega))
  have eq0 := paired_eq hf w0L w1L (by omega) (by omega) (by omega)
  have eq1 := paired_eq hf w2L w0M (by omega) (by omega) (by omega)
  have eq2 := paired_eq hf w2L w1L (by omega) (by omega) (by omega)
  cases s0 <;> cases s1 <;> cases s2 <;> contradiction

private theorem exclude_acdxb {n : ℕ} {f : Rule n} (hf : Alt f) {l a b c d x : Fin n}
    (h0o : a ≤ c) (h1o : c ≤ d) (h2o : d ≤ x) (h3o : x ≤ b)
    (h0 : symReward f l a b c) (h1 : symReward f l a b d) (h2 : symReward f l c d x) : False := by
  obtain ⟨hl0, hu0, s0, w0L, w0M, w0R⟩ := paired_of_reward (sorted_reward (sym_swap (sym_rotate (sym_rotate h0))) (by omega) (by omega))
  obtain ⟨hl1, hu1, s1, w1L, w1M, w1R⟩ := paired_of_reward (sorted_reward (sym_swap (sym_rotate (sym_rotate h1))) (by omega) (by omega))
  obtain ⟨hl2, hu2, s2, w2L, w2M, w2R⟩ := paired_of_reward (sorted_reward h2 (by omega) (by omega))
  have eq0 := paired_eq hf w2L w0M (by omega) (by omega) (by omega)
  have eq1 := paired_eq hf w0R w2R (by omega) (by omega) (by omega)
  cases s0 <;> cases s1 <;> cases s2 <;> contradiction

private theorem exclude_acxbd {n : ℕ} {f : Rule n} (hf : Alt f) {l a b c d x : Fin n}
    (h0o : a ≤ c) (h1o : c ≤ x) (h2o : x ≤ b) (h3o : b ≤ d)
    (h0 : symReward f l a b c) (h1 : symReward f l a b d) (h2 : symReward f l c d x) : False := by
  obtain ⟨hl0, hu0, s0, w0L, w0M, w0R⟩ := paired_of_reward (sorted_reward (sym_swap (sym_rotate (sym_rotate h0))) (by omega) (by omega))
  obtain ⟨hl1, hu1, s1, w1L, w1M, w1R⟩ := paired_of_reward (sorted_reward h1 (by omega) (by omega))
  obtain ⟨hl2, hu2, s2, w2L, w2M, w2R⟩ := paired_of_reward (sorted_reward (sym_swap (sym_rotate (sym_rotate h2))) (by omega) (by omega))
  have eq0 := paired_eq hf w0L w1L (by omega) (by omega) (by omega)
  have eq1 := paired_eq hf w1M w0R (by omega) (by omega) (by omega)
  cases s0 <;> cases s1 <;> cases s2 <;> contradiction

private theorem exclude_acxdb {n : ℕ} {f : Rule n} (hf : Alt f) {l a b c d x : Fin n}
    (h0o : a ≤ c) (h1o : c ≤ x) (h2o : x ≤ d) (h3o : d ≤ b)
    (h0 : symReward f l a b c) (h1 : symReward f l a b d) (h2 : symReward f l c d x) : False := by
  obtain ⟨hl0, hu0, s0, w0L, w0M, w0R⟩ := paired_of_reward (sorted_reward (sym_swap (sym_rotate (sym_rotate h0))) (by omega) (by omega))
  obtain ⟨hl1, hu1, s1, w1L, w1M, w1R⟩ := paired_of_reward (sorted_reward (sym_swap (sym_rotate (sym_rotate h1))) (by omega) (by omega))
  obtain ⟨hl2, hu2, s2, w2L, w2M, w2R⟩ := paired_of_reward (sorted_reward (sym_swap (sym_rotate (sym_rotate h2))) (by omega) (by omega))
  have eq0 := paired_eq hf w2L w0M (by omega) (by omega) (by omega)
  have eq1 := paired_eq hf w0R w2R (by omega) (by omega) (by omega)
  cases s0 <;> cases s1 <;> cases s2 <;> contradiction

private theorem exclude_axbcd {n : ℕ} {f : Rule n} (hf : Alt f) {l a b c d x : Fin n}
    (h0o : a ≤ x) (h1o : x ≤ b) (h2o : b ≤ c) (h3o : c ≤ d)
    (h0 : symReward f l a b c) (h1 : symReward f l a b d) (h2 : symReward f l c d x) : False := by
  obtain ⟨hl0, hu0, s0, w0L, w0M, w0R⟩ := paired_of_reward (sorted_reward h0 (by omega) (by omega))
  obtain ⟨hl1, hu1, s1, w1L, w1M, w1R⟩ := paired_of_reward (sorted_reward h1 (by omega) (by omega))
  obtain ⟨hl2, hu2, s2, w2L, w2M, w2R⟩ := paired_of_reward (sorted_reward (sym_rotate (sym_rotate h2)) (by omega) (by omega))
  have eq0 := paired_eq hf w0L w1L (by omega) (by omega) (by omega)
  have eq1 := paired_eq hf w2M w0R (by omega) (by omega) (by omega)
  have eq2 := paired_eq hf w1R w2R (by omega) (by omega) (by omega)
  cases s0 <;> cases s1 <;> cases s2 <;> contradiction

private theorem exclude_axcbd {n : ℕ} {f : Rule n} (hf : Alt f) {l a b c d x : Fin n}
    (h0o : a ≤ x) (h1o : x ≤ c) (h2o : c ≤ b) (h3o : b ≤ d)
    (h0 : symReward f l a b c) (h1 : symReward f l a b d) (h2 : symReward f l c d x) : False := by
  obtain ⟨hl0, hu0, s0, w0L, w0M, w0R⟩ := paired_of_reward (sorted_reward (sym_swap (sym_rotate (sym_rotate h0))) (by omega) (by omega))
  obtain ⟨hl1, hu1, s1, w1L, w1M, w1R⟩ := paired_of_reward (sorted_reward h1 (by omega) (by omega))
  obtain ⟨hl2, hu2, s2, w2L, w2M, w2R⟩ := paired_of_reward (sorted_reward (sym_rotate (sym_rotate h2)) (by omega) (by omega))
  have eq0 := paired_eq hf w0L w1L (by omega) (by omega) (by omega)
  have eq1 := paired_eq hf w1M w0R (by omega) (by omega) (by omega)
  cases s0 <;> cases s1 <;> cases s2 <;> contradiction

private theorem exclude_axcdb {n : ℕ} {f : Rule n} (hf : Alt f) {l a b c d x : Fin n}
    (h0o : a ≤ x) (h1o : x ≤ c) (h2o : c ≤ d) (h3o : d ≤ b)
    (h0 : symReward f l a b c) (h1 : symReward f l a b d) (h2 : symReward f l c d x) : False := by
  obtain ⟨hl0, hu0, s0, w0L, w0M, w0R⟩ := paired_of_reward (sorted_reward (sym_swap (sym_rotate (sym_rotate h0))) (by omega) (by omega))
  obtain ⟨hl1, hu1, s1, w1L, w1M, w1R⟩ := paired_of_reward (sorted_reward (sym_swap (sym_rotate (sym_rotate h1))) (by omega) (by omega))
  obtain ⟨hl2, hu2, s2, w2L, w2M, w2R⟩ := paired_of_reward (sorted_reward (sym_rotate (sym_rotate h2)) (by omega) (by omega))
  have eq0 := paired_eq hf w2L w1L (by omega) (by omega) (by omega)
  have eq1 := paired_eq hf w1M w2R (by omega) (by omega) (by omega)
  cases s0 <;> cases s1 <;> cases s2 <;> contradiction

private theorem exclude_cabdx {n : ℕ} {f : Rule n} (hf : Alt f) {l a b c d x : Fin n}
    (h0o : c ≤ a) (h1o : a ≤ b) (h2o : b ≤ d) (h3o : d ≤ x)
    (h0 : symReward f l a b c) (h1 : symReward f l a b d) (h2 : symReward f l c d x) : False := by
  obtain ⟨hl0, hu0, s0, w0L, w0M, w0R⟩ := paired_of_reward (sorted_reward (sym_rotate (sym_rotate h0)) (by omega) (by omega))
  obtain ⟨hl1, hu1, s1, w1L, w1M, w1R⟩ := paired_of_reward (sorted_reward h1 (by omega) (by omega))
  obtain ⟨hl2, hu2, s2, w2L, w2M, w2R⟩ := paired_of_reward (sorted_reward h2 (by omega) (by omega))
  have eq0 := paired_eq hf w0L w2L (by omega) (by omega) (by omega)
  have eq1 := paired_eq hf w2M w0R (by omega) (by omega) (by omega)
  cases s0 <;> cases s1 <;> cases s2 <;> contradiction

private theorem exclude_cabxd {n : ℕ} {f : Rule n} (hf : Alt f) {l a b c d x : Fin n}
    (h0o : c ≤ a) (h1o : a ≤ b) (h2o : b ≤ x) (h3o : x ≤ d)
    (h0 : symReward f l a b c) (h1 : symReward f l a b d) (h2 : symReward f l c d x) : False := by
  obtain ⟨hl0, hu0, s0, w0L, w0M, w0R⟩ := paired_of_reward (sorted_reward (sym_rotate (sym_rotate h0)) (by omega) (by omega))
  obtain ⟨hl1, hu1, s1, w1L, w1M, w1R⟩ := paired_of_reward (sorted_reward h1 (by omega) (by omega))
  obtain ⟨hl2, hu2, s2, w2L, w2M, w2R⟩ := paired_of_reward (sorted_reward (sym_swap (sym_rotate (sym_rotate h2))) (by omega) (by omega))
  have eq0 := paired_eq hf w0L w2L (by omega) (by omega) (by omega)
  have eq1 := paired_eq hf w2M w0R (by omega) (by omega) (by omega)
  cases s0 <;> cases s1 <;> cases s2 <;> contradiction

private theorem exclude_cadbx {n : ℕ} {f : Rule n} (hf : Alt f) {l a b c d x : Fin n}
    (h0o : c ≤ a) (h1o : a ≤ d) (h2o : d ≤ b) (h3o : b ≤ x)
    (h0 : symReward f l a b c) (h1 : symReward f l a b d) (h2 : symReward f l c d x) : False := by
  obtain ⟨hl0, hu0, s0, w0L, w0M, w0R⟩ := paired_of_reward (sorted_reward (sym_rotate (sym_rotate h0)) (by omega) (by omega))
  obtain ⟨hl1, hu1, s1, w1L, w1M, w1R⟩ := paired_of_reward (sorted_reward (sym_swap (sym_rotate (sym_rotate h1))) (by omega) (by omega))
  obtain ⟨hl2, hu2, s2, w2L, w2M, w2R⟩ := paired_of_reward (sorted_reward h2 (by omega) (by omega))
  have eq0 := paired_eq hf w1L w0M (by omega) (by omega) (by omega)
  have eq1 := paired_eq hf w0R w1R (by omega) (by omega) (by omega)
  cases s0 <;> cases s1 <;> cases s2 <;> contradiction

private theorem exclude_cadxb {n : ℕ} {f : Rule n} (hf : Alt f) {l a b c d x : Fin n}
    (h0o : c ≤ a) (h1o : a ≤ d) (h2o : d ≤ x) (h3o : x ≤ b)
    (h0 : symReward f l a b c) (h1 : symReward f l a b d) (h2 : symReward f l c d x) : False := by
  obtain ⟨hl0, hu0, s0, w0L, w0M, w0R⟩ := paired_of_reward (sorted_reward (sym_rotate (sym_rotate h0)) (by omega) (by omega))
  obtain ⟨hl1, hu1, s1, w1L, w1M, w1R⟩ := paired_of_reward (sorted_reward (sym_swap (sym_rotate (sym_rotate h1))) (by omega) (by omega))
  obtain ⟨hl2, hu2, s2, w2L, w2M, w2R⟩ := paired_of_reward (sorted_reward h2 (by omega) (by omega))
  have eq0 := paired_eq hf w1L w0M (by omega) (by omega) (by omega)
  have eq1 := paired_eq hf w0R w1R (by omega) (by omega) (by omega)
  cases s0 <;> cases s1 <;> cases s2 <;> contradiction

private theorem exclude_caxbd {n : ℕ} {f : Rule n} (hf : Alt f) {l a b c d x : Fin n}
    (h0o : c ≤ a) (h1o : a ≤ x) (h2o : x ≤ b) (h3o : b ≤ d)
    (h0 : symReward f l a b c) (h1 : symReward f l a b d) (h2 : symReward f l c d x) : False := by
  obtain ⟨hl0, hu0, s0, w0L, w0M, w0R⟩ := paired_of_reward (sorted_reward (sym_rotate (sym_rotate h0)) (by omega) (by omega))
  obtain ⟨hl1, hu1, s1, w1L, w1M, w1R⟩ := paired_of_reward (sorted_reward h1 (by omega) (by omega))
  obtain ⟨hl2, hu2, s2, w2L, w2M, w2R⟩ := paired_of_reward (sorted_reward (sym_swap (sym_rotate (sym_rotate h2))) (by omega) (by omega))
  have eq0 := paired_eq hf w0L w2L (by omega) (by omega) (by omega)
  have eq1 := paired_eq hf w1L w0M (by omega) (by omega) (by omega)
  have eq2 := paired_eq hf w2R w1R (by omega) (by omega) (by omega)
  cases s0 <;> cases s1 <;> cases s2 <;> contradiction

private theorem exclude_caxdb {n : ℕ} {f : Rule n} (hf : Alt f) {l a b c d x : Fin n}
    (h0o : c ≤ a) (h1o : a ≤ x) (h2o : x ≤ d) (h3o : d ≤ b)
    (h0 : symReward f l a b c) (h1 : symReward f l a b d) (h2 : symReward f l c d x) : False := by
  obtain ⟨hl0, hu0, s0, w0L, w0M, w0R⟩ := paired_of_reward (sorted_reward (sym_rotate (sym_rotate h0)) (by omega) (by omega))
  obtain ⟨hl1, hu1, s1, w1L, w1M, w1R⟩ := paired_of_reward (sorted_reward (sym_swap (sym_rotate (sym_rotate h1))) (by omega) (by omega))
  obtain ⟨hl2, hu2, s2, w2L, w2M, w2R⟩ := paired_of_reward (sorted_reward (sym_swap (sym_rotate (sym_rotate h2))) (by omega) (by omega))
  have eq0 := paired_eq hf w1L w0M (by omega) (by omega) (by omega)
  have eq1 := paired_eq hf w0R w1R (by omega) (by omega) (by omega)
  cases s0 <;> cases s1 <;> cases s2 <;> contradiction

private theorem exclude_cdabx {n : ℕ} {f : Rule n} (hf : Alt f) {l a b c d x : Fin n}
    (h0o : c ≤ d) (h1o : d ≤ a) (h2o : a ≤ b) (h3o : b ≤ x)
    (h0 : symReward f l a b c) (h1 : symReward f l a b d) (h2 : symReward f l c d x) : False := by
  obtain ⟨hl0, hu0, s0, w0L, w0M, w0R⟩ := paired_of_reward (sorted_reward (sym_rotate (sym_rotate h0)) (by omega) (by omega))
  obtain ⟨hl1, hu1, s1, w1L, w1M, w1R⟩ := paired_of_reward (sorted_reward (sym_rotate (sym_rotate h1)) (by omega) (by omega))
  obtain ⟨hl2, hu2, s2, w2L, w2M, w2R⟩ := paired_of_reward (sorted_reward h2 (by omega) (by omega))
  have eq0 := paired_eq hf w1L w2M (by omega) (by omega) (by omega)
  have eq1 := paired_eq hf w2R w1R (by omega) (by omega) (by omega)
  cases s0 <;> cases s1 <;> cases s2 <;> contradiction

private theorem exclude_cdaxb {n : ℕ} {f : Rule n} (hf : Alt f) {l a b c d x : Fin n}
    (h0o : c ≤ d) (h1o : d ≤ a) (h2o : a ≤ x) (h3o : x ≤ b)
    (h0 : symReward f l a b c) (h1 : symReward f l a b d) (h2 : symReward f l c d x) : False := by
  obtain ⟨hl0, hu0, s0, w0L, w0M, w0R⟩ := paired_of_reward (sorted_reward (sym_rotate (sym_rotate h0)) (by omega) (by omega))
  obtain ⟨hl1, hu1, s1, w1L, w1M, w1R⟩ := paired_of_reward (sorted_reward (sym_rotate (sym_rotate h1)) (by omega) (by omega))
  obtain ⟨hl2, hu2, s2, w2L, w2M, w2R⟩ := paired_of_reward (sorted_reward h2 (by omega) (by omega))
  have eq0 := paired_eq hf w1L w0L (by omega) (by omega) (by omega)
  have eq1 := paired_eq hf w2L w0L (by omega) (by omega) (by omega)
  have eq2 := paired_eq hf w1L w2M (by omega) (by omega) (by omega)
  cases s0 <;> cases s1 <;> cases s2 <;> contradiction

private theorem exclude_cdxab {n : ℕ} {f : Rule n} (hf : Alt f) {l a b c d x : Fin n}
    (h0o : c ≤ d) (h1o : d ≤ x) (h2o : x ≤ a) (h3o : a ≤ b)
    (h0 : symReward f l a b c) (h1 : symReward f l a b d) (h2 : symReward f l c d x) : False := by
  obtain ⟨hl0, hu0, s0, w0L, w0M, w0R⟩ := paired_of_reward (sorted_reward (sym_rotate (sym_rotate h0)) (by omega) (by omega))
  obtain ⟨hl1, hu1, s1, w1L, w1M, w1R⟩ := paired_of_reward (sorted_reward (sym_rotate (sym_rotate h1)) (by omega) (by omega))
  obtain ⟨hl2, hu2, s2, w2L, w2M, w2R⟩ := paired_of_reward (sorted_reward h2 (by omega) (by omega))
  have eq0 := paired_eq hf w2L w0L (by omega) (by omega) (by omega)
  have eq1 := paired_eq hf w0M w2R (by omega) (by omega) (by omega)
  cases s0 <;> cases s1 <;> cases s2 <;> contradiction

private theorem exclude_cxabd {n : ℕ} {f : Rule n} (hf : Alt f) {l a b c d x : Fin n}
    (h0o : c ≤ x) (h1o : x ≤ a) (h2o : a ≤ b) (h3o : b ≤ d)
    (h0 : symReward f l a b c) (h1 : symReward f l a b d) (h2 : symReward f l c d x) : False := by
  obtain ⟨hl0, hu0, s0, w0L, w0M, w0R⟩ := paired_of_reward (sorted_reward (sym_rotate (sym_rotate h0)) (by omega) (by omega))
  obtain ⟨hl1, hu1, s1, w1L, w1M, w1R⟩ := paired_of_reward (sorted_reward h1 (by omega) (by omega))
  obtain ⟨hl2, hu2, s2, w2L, w2M, w2R⟩ := paired_of_reward (sorted_reward (sym_swap (sym_rotate (sym_rotate h2))) (by omega) (by omega))
  have eq0 := paired_eq hf w1L w2M (by omega) (by omega) (by omega)
  have eq1 := paired_eq hf w2R w1R (by omega) (by omega) (by omega)
  cases s0 <;> cases s1 <;> cases s2 <;> contradiction

private theorem exclude_cxadb {n : ℕ} {f : Rule n} (hf : Alt f) {l a b c d x : Fin n}
    (h0o : c ≤ x) (h1o : x ≤ a) (h2o : a ≤ d) (h3o : d ≤ b)
    (h0 : symReward f l a b c) (h1 : symReward f l a b d) (h2 : symReward f l c d x) : False := by
  obtain ⟨hl0, hu0, s0, w0L, w0M, w0R⟩ := paired_of_reward (sorted_reward (sym_rotate (sym_rotate h0)) (by omega) (by omega))
  obtain ⟨hl1, hu1, s1, w1L, w1M, w1R⟩ := paired_of_reward (sorted_reward (sym_swap (sym_rotate (sym_rotate h1))) (by omega) (by omega))
  obtain ⟨hl2, hu2, s2, w2L, w2M, w2R⟩ := paired_of_reward (sorted_reward (sym_swap (sym_rotate (sym_rotate h2))) (by omega) (by omega))
  have eq0 := paired_eq hf w1L w0M (by omega) (by omega) (by omega)
  have eq1 := paired_eq hf w0R w1R (by omega) (by omega) (by omega)
  cases s0 <;> cases s1 <;> cases s2 <;> contradiction

private theorem exclude_cxdab {n : ℕ} {f : Rule n} (hf : Alt f) {l a b c d x : Fin n}
    (h0o : c ≤ x) (h1o : x ≤ d) (h2o : d ≤ a) (h3o : a ≤ b)
    (h0 : symReward f l a b c) (h1 : symReward f l a b d) (h2 : symReward f l c d x) : False := by
  obtain ⟨hl0, hu0, s0, w0L, w0M, w0R⟩ := paired_of_reward (sorted_reward (sym_rotate (sym_rotate h0)) (by omega) (by omega))
  obtain ⟨hl1, hu1, s1, w1L, w1M, w1R⟩ := paired_of_reward (sorted_reward (sym_rotate (sym_rotate h1)) (by omega) (by omega))
  obtain ⟨hl2, hu2, s2, w2L, w2M, w2R⟩ := paired_of_reward (sorted_reward (sym_swap (sym_rotate (sym_rotate h2))) (by omega) (by omega))
  have eq0 := paired_eq hf w2L w0L (by omega) (by omega) (by omega)
  have eq1 := paired_eq hf w0M w2R (by omega) (by omega) (by omega)
  cases s0 <;> cases s1 <;> cases s2 <;> contradiction

private theorem exclude_xabcd {n : ℕ} {f : Rule n} (hf : Alt f) {l a b c d x : Fin n}
    (h0o : x ≤ a) (h1o : a ≤ b) (h2o : b ≤ c) (h3o : c ≤ d)
    (h0 : symReward f l a b c) (h1 : symReward f l a b d) (h2 : symReward f l c d x) : False := by
  obtain ⟨hl0, hu0, s0, w0L, w0M, w0R⟩ := paired_of_reward (sorted_reward h0 (by omega) (by omega))
  obtain ⟨hl1, hu1, s1, w1L, w1M, w1R⟩ := paired_of_reward (sorted_reward h1 (by omega) (by omega))
  obtain ⟨hl2, hu2, s2, w2L, w2M, w2R⟩ := paired_of_reward (sorted_reward (sym_rotate (sym_rotate h2)) (by omega) (by omega))
  have eq0 := paired_eq hf w0L w2L (by omega) (by omega) (by omega)
  have eq1 := paired_eq hf w2M w0R (by omega) (by omega) (by omega)
  cases s0 <;> cases s1 <;> cases s2 <;> contradiction

private theorem exclude_xacbd {n : ℕ} {f : Rule n} (hf : Alt f) {l a b c d x : Fin n}
    (h0o : x ≤ a) (h1o : a ≤ c) (h2o : c ≤ b) (h3o : b ≤ d)
    (h0 : symReward f l a b c) (h1 : symReward f l a b d) (h2 : symReward f l c d x) : False := by
  obtain ⟨hl0, hu0, s0, w0L, w0M, w0R⟩ := paired_of_reward (sorted_reward (sym_swap (sym_rotate (sym_rotate h0))) (by omega) (by omega))
  obtain ⟨hl1, hu1, s1, w1L, w1M, w1R⟩ := paired_of_reward (sorted_reward h1 (by omega) (by omega))
  obtain ⟨hl2, hu2, s2, w2L, w2M, w2R⟩ := paired_of_reward (sorted_reward (sym_rotate (sym_rotate h2)) (by omega) (by omega))
  have eq0 := paired_eq hf w0L w1L (by omega) (by omega) (by omega)
  have eq1 := paired_eq hf w1M w0R (by omega) (by omega) (by omega)
  cases s0 <;> cases s1 <;> cases s2 <;> contradiction

private theorem exclude_xacdb {n : ℕ} {f : Rule n} (hf : Alt f) {l a b c d x : Fin n}
    (h0o : x ≤ a) (h1o : a ≤ c) (h2o : c ≤ d) (h3o : d ≤ b)
    (h0 : symReward f l a b c) (h1 : symReward f l a b d) (h2 : symReward f l c d x) : False := by
  obtain ⟨hl0, hu0, s0, w0L, w0M, w0R⟩ := paired_of_reward (sorted_reward (sym_swap (sym_rotate (sym_rotate h0))) (by omega) (by omega))
  obtain ⟨hl1, hu1, s1, w1L, w1M, w1R⟩ := paired_of_reward (sorted_reward (sym_swap (sym_rotate (sym_rotate h1))) (by omega) (by omega))
  obtain ⟨hl2, hu2, s2, w2L, w2M, w2R⟩ := paired_of_reward (sorted_reward (sym_rotate (sym_rotate h2)) (by omega) (by omega))
  have eq0 := paired_eq hf w0L w1L (by omega) (by omega) (by omega)
  have eq1 := paired_eq hf w0L w2L (by omega) (by omega) (by omega)
  have eq2 := paired_eq hf w1M w2R (by omega) (by omega) (by omega)
  cases s0 <;> cases s1 <;> cases s2 <;> contradiction

private theorem exclude_xcabd {n : ℕ} {f : Rule n} (hf : Alt f) {l a b c d x : Fin n}
    (h0o : x ≤ c) (h1o : c ≤ a) (h2o : a ≤ b) (h3o : b ≤ d)
    (h0 : symReward f l a b c) (h1 : symReward f l a b d) (h2 : symReward f l c d x) : False := by
  obtain ⟨hl0, hu0, s0, w0L, w0M, w0R⟩ := paired_of_reward (sorted_reward (sym_rotate (sym_rotate h0)) (by omega) (by omega))
  obtain ⟨hl1, hu1, s1, w1L, w1M, w1R⟩ := paired_of_reward (sorted_reward h1 (by omega) (by omega))
  obtain ⟨hl2, hu2, s2, w2L, w2M, w2R⟩ := paired_of_reward (sorted_reward (sym_rotate (sym_rotate h2)) (by omega) (by omega))
  have eq0 := paired_eq hf w0L w2M (by omega) (by omega) (by omega)
  have eq1 := paired_eq hf w2R w0R (by omega) (by omega) (by omega)
  cases s0 <;> cases s1 <;> cases s2 <;> contradiction

private theorem exclude_xcadb {n : ℕ} {f : Rule n} (hf : Alt f) {l a b c d x : Fin n}
    (h0o : x ≤ c) (h1o : c ≤ a) (h2o : a ≤ d) (h3o : d ≤ b)
    (h0 : symReward f l a b c) (h1 : symReward f l a b d) (h2 : symReward f l c d x) : False := by
  obtain ⟨hl0, hu0, s0, w0L, w0M, w0R⟩ := paired_of_reward (sorted_reward (sym_rotate (sym_rotate h0)) (by omega) (by omega))
  obtain ⟨hl1, hu1, s1, w1L, w1M, w1R⟩ := paired_of_reward (sorted_reward (sym_swap (sym_rotate (sym_rotate h1))) (by omega) (by omega))
  obtain ⟨hl2, hu2, s2, w2L, w2M, w2R⟩ := paired_of_reward (sorted_reward (sym_rotate (sym_rotate h2)) (by omega) (by omega))
  have eq0 := paired_eq hf w1L w0M (by omega) (by omega) (by omega)
  have eq1 := paired_eq hf w0R w1R (by omega) (by omega) (by omega)
  cases s0 <;> cases s1 <;> cases s2 <;> contradiction

private theorem exclude_xcdab {n : ℕ} {f : Rule n} (hf : Alt f) {l a b c d x : Fin n}
    (h0o : x ≤ c) (h1o : c ≤ d) (h2o : d ≤ a) (h3o : a ≤ b)
    (h0 : symReward f l a b c) (h1 : symReward f l a b d) (h2 : symReward f l c d x) : False := by
  obtain ⟨hl0, hu0, s0, w0L, w0M, w0R⟩ := paired_of_reward (sorted_reward (sym_rotate (sym_rotate h0)) (by omega) (by omega))
  obtain ⟨hl1, hu1, s1, w1L, w1M, w1R⟩ := paired_of_reward (sorted_reward (sym_rotate (sym_rotate h1)) (by omega) (by omega))
  obtain ⟨hl2, hu2, s2, w2L, w2M, w2R⟩ := paired_of_reward (sorted_reward (sym_rotate (sym_rotate h2)) (by omega) (by omega))
  have eq0 := paired_eq hf w1L w0L (by omega) (by omega) (by omega)
  have eq1 := paired_eq hf w0M w2R (by omega) (by omega) (by omega)
  have eq2 := paired_eq hf w1L w2R (by omega) (by omega) (by omega)
  cases s0 <;> cases s1 <;> cases s2 <;> contradiction

private theorem ordered_cancel {n : ℕ} {f : Rule n} (hf : Alt f) {l a b c d x : Fin n}
    (hab : a ≤ b) (hcd : c ≤ d) (h0 : symReward f l a b c) (h1 : symReward f l a b d)
    (h2 : symReward f l c d x) : False := by
  rcases le_total a c with hac | hca
  ·
    rcases le_total c x with hcx | hxc
    ·
      rcases le_total d x with hdx | hxd
      ·
        rcases le_total b d with hbd | hdb
        ·
          rcases le_total b c with hbc | hcb
          ·
            exact exclude_abcdx hf (by omega) (by omega) (by omega) (by omega) h0 h1 h2
          ·
            exact exclude_acbdx hf (by omega) (by omega) (by omega) (by omega) h0 h1 h2
        ·
          rcases le_total b x with hbx | hxb
          ·
            exact exclude_acdbx hf (by omega) (by omega) (by omega) (by omega) h0 h1 h2
          ·
            exact exclude_acdxb hf (by omega) (by omega) (by omega) (by omega) h0 h1 h2
      ·
        rcases le_total b x with hbx | hxb
        ·
          rcases le_total b c with hbc | hcb
          ·
            exact exclude_abcxd hf (by omega) (by omega) (by omega) (by omega) h0 h1 h2
          ·
            exact exclude_acbxd hf (by omega) (by omega) (by omega) (by omega) h0 h1 h2
        ·
          rcases le_total b d with hbd | hdb
          ·
            exact exclude_acxbd hf (by omega) (by omega) (by omega) (by omega) h0 h1 h2
          ·
            exact exclude_acxdb hf (by omega) (by omega) (by omega) (by omega) h0 h1 h2
    ·
      rcases le_total a x with hax | hxa
      ·
        rcases le_total b c with hbc | hcb
        ·
          rcases le_total b x with hbx | hxb
          ·
            exact exclude_abxcd hf (by omega) (by omega) (by omega) (by omega) h0 h1 h2
          ·
            exact exclude_axbcd hf (by omega) (by omega) (by omega) (by omega) h0 h1 h2
        ·
          rcases le_total b d with hbd | hdb
          ·
            exact exclude_axcbd hf (by omega) (by omega) (by omega) (by omega) h0 h1 h2
          ·
            exact exclude_axcdb hf (by omega) (by omega) (by omega) (by omega) h0 h1 h2
      ·
        rcases le_total b c with hbc | hcb
        ·
          exact exclude_xabcd hf (by omega) (by omega) (by omega) (by omega) h0 h1 h2
        ·
          rcases le_total b d with hbd | hdb
          ·
            exact exclude_xacbd hf (by omega) (by omega) (by omega) (by omega) h0 h1 h2
          ·
            exact exclude_xacdb hf (by omega) (by omega) (by omega) (by omega) h0 h1 h2
  ·
    rcases le_total a x with hax | hxa
    ·
      rcases le_total b x with hbx | hxb
      ·
        rcases le_total b d with hbd | hdb
        ·
          rcases le_total d x with hdx | hxd
          ·
            exact exclude_cabdx hf (by omega) (by omega) (by omega) (by omega) h0 h1 h2
          ·
            exact exclude_cabxd hf (by omega) (by omega) (by omega) (by omega) h0 h1 h2
        ·
          rcases le_total a d with had | hda
          ·
            exact exclude_cadbx hf (by omega) (by omega) (by omega) (by omega) h0 h1 h2
          ·
            exact exclude_cdabx hf (by omega) (by omega) (by omega) (by omega) h0 h1 h2
      ·
        rcases le_total d x with hdx | hxd
        ·
          rcases le_total a d with had | hda
          ·
            exact exclude_cadxb hf (by omega) (by omega) (by omega) (by omega) h0 h1 h2
          ·
            exact exclude_cdaxb hf (by omega) (by omega) (by omega) (by omega) h0 h1 h2
        ·
          rcases le_total b d with hbd | hdb
          ·
            exact exclude_caxbd hf (by omega) (by omega) (by omega) (by omega) h0 h1 h2
          ·
            exact exclude_caxdb hf (by omega) (by omega) (by omega) (by omega) h0 h1 h2
    ·
      rcases le_total a d with had | hda
      ·
        rcases le_total b d with hbd | hdb
        ·
          rcases le_total c x with hcx | hxc
          ·
            exact exclude_cxabd hf (by omega) (by omega) (by omega) (by omega) h0 h1 h2
          ·
            exact exclude_xcabd hf (by omega) (by omega) (by omega) (by omega) h0 h1 h2
        ·
          rcases le_total c x with hcx | hxc
          ·
            exact exclude_cxadb hf (by omega) (by omega) (by omega) (by omega) h0 h1 h2
          ·
            exact exclude_xcadb hf (by omega) (by omega) (by omega) (by omega) h0 h1 h2
      ·
        rcases le_total c x with hcx | hxc
        ·
          rcases le_total d x with hdx | hxd
          ·
            exact exclude_cdxab hf (by omega) (by omega) (by omega) (by omega) h0 h1 h2
          ·
            exact exclude_cxdab hf (by omega) (by omega) (by omega) (by omega) h0 h1 h2
        ·
          exact exclude_xcdab hf (by omega) (by omega) (by omega) (by omega) h0 h1 h2

theorem reward_support {n : ℕ} {f : Rule n} {l a b c : Fin n} (h : reward f l a b c) :
    l < a ∧ a < b ∧ b < c ∧ c < l.rev := ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

theorem sym_cancel {n : ℕ} {f : Rule n} (hf : Alt f) {l a b c d x : Fin n}
    (h0 : symReward f l a b c) (h1 : symReward f l a b d)
    (h2 : symReward f l c d x) : False := by
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · exact ordered_cancel hf hab hcd h0 h1 h2
  · exact ordered_cancel hf hab hdc h1 h0 (sym_swap h2)
  · exact ordered_cancel hf hba hcd (sym_swap h0) (sym_swap h1) h2
  · exact ordered_cancel hf hba hdc (sym_swap h1) (sym_swap h0) (sym_swap h2)

def shellFamily {n : ℕ} (f : Rule n) (hf : Alt f) (l : Fin n) :
    Cancel.Family {a : Fin n // l < a ∧ a < l.rev} where
  edge a b c := symReward f l a.val b.val c.val
  swap := sym_swap
  rotate := sym_rotate
  ne h eq := sym_ne h (congrArg Subtype.val eq)
  cancel h₁ h₂ _ _ h₃ := sym_cancel hf h₁ h₂ h₃

theorem shellFamily_edge_iff {n : ℕ} (f : Rule n) (hf : Alt f) (l : Fin n)
    (a b c : {a : Fin n // l < a ∧ a < l.rev}) (hab : a < b) (hbc : b < c) :
    (shellFamily f hf l).edge a b c ↔ reward f l a.val b.val c.val :=
  ⟨fun h => sorted_reward h (le_of_lt hab) (le_of_lt hbc), Or.inl⟩

end Colouring
