module

public import TreeStrip

@[expose] public section


/-!
The rule uses the same ordering of blocks at every stage, with the colours
reversed on the child. Thus a left erosion in the physical interval model
is represented by a right erosion followed by colour reversal. All formulas
below concern the actual measurable rule defined here on three unit seeds.
-/

open MeasureTheory Set Filter
open scoped unitInterval Topology

noncomputable section
namespace Colouring.Tree

def coeff (r : ℝ) : ℝ := -2 * (1+r)^2 * (r^2-2*r+2) / (3*(1+r^2))
def value (r u : ℝ) : ℝ := ((3 * coeff r + 8)*u^4 - 12*u^3 + 12*u^2 - 4*u + 12)/48

/-- A stage has shorter length i and total length L. It erodes down to B,
jumps to A, then runs the complementary child. -/
structure Stage where
  r : ℝ
  i : ℝ
  L : I
  hr : 0 < r
  hr' : r ≤ 1/2
  hi : 0 ≤ i
  fit : (2+r-r^2)*i ≤ (L:ℝ)

namespace Stage
variable (s : Stage)

lemma ab_le : (1+s.r)*s.i ≤ (2+s.r-s.r^2)*s.i := by
  apply mul_le_mul_of_nonneg_right _ s.hi
  nlinarith [s.hr,s.hr']

lemma a_pos : 0 ≤ (1+s.r)*s.i :=
  mul_nonneg (by linarith [s.hr]) s.hi

def A : I := ⟨(1+s.r)*s.i, s.a_pos, s.ab_le.trans (s.fit.trans s.L.2.2)⟩
def B : I := ⟨(2+s.r-s.r^2)*s.i, s.a_pos.trans s.ab_le, s.fit.trans s.L.2.2⟩

lemma ab : s.A ≤ s.B := s.ab_le
lemma bl : s.B ≤ s.L := s.fit

def child : Stage where
  r := s.r
  i := s.i * s.r
  L := s.A
  hr := s.hr
  hr' := s.hr'
  hi := mul_nonneg s.hi s.hr.le
  fit := by
    change _ ≤ (1+s.r)*s.i
    rw [← mul_assoc, mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ s.hi
    nlinarith [s.hr, s.hr', pow_nonneg s.hr.le 3]

def layer (f : Event) := erode s.B s.L (jump s.A s.B (flip s.A f))
lemma layer_meas {f : Event} (hf : MeasurableSet f) : MeasurableSet (s.layer f) :=
  erode_meas _ _ (jump_meas _ _ (flip_meas _ hf))

lemma layer_sub (f : Event) : s.layer f ⊆ cube s.L :=
  erode_sub s.bl (jump_sub s.ab (flip_sub _ _))

def approx (s : Stage) : ℕ → Event
  | 0 => ∅
  | n+1 => s.layer (approx s.child n)

lemma approx_meas (n : ℕ) : MeasurableSet (s.approx n) := by
  induction n generalizing s with
  | zero => exact MeasurableSet.empty
  | succ n ih => exact s.layer_meas (ih s.child)

def rule : Event := ⋃ n : ℕ, ⋂ m : ℕ, ⋂ (_ : n ≤ m), s.approx m

lemma rule_meas : MeasurableSet s.rule :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun m =>
    MeasurableSet.iInter fun _ => s.approx_meas m

lemma rule_sub : s.rule ⊆ cube s.L := by
  intro x hx
  simp only [rule, mem_iUnion, mem_iInter] at hx
  obtain ⟨n,hn⟩ := hx
  exact s.layer_sub _ (hn (n+1) (by omega))

lemma stable_aux (x : Triple) (k : ℕ)
    (h : ¬ (0 < (x.1:ℝ) ∧ (x.1:ℝ) ≤ (1+s.r)*s.i*s.r^k)) :
    ∃ n : ℕ, ∀ m ≥ n, x ∈ s.approx m ↔ x ∈ s.approx n := by
  induction k generalizing s with
  | zero =>
    have hx : x ∉ cube s.A := by
      intro hx
      exact h ⟨hx.1.1, by rw [pow_zero,mul_one]; exact hx.1.2⟩
    refine ⟨1, ?_⟩
    rintro (_|m) hm
    · omega
    · simp [approx, layer, erode, jump, flip, hx]
  | succ k ih =>
    have h' : ¬ (0 < (x.1:ℝ) ∧ (x.1:ℝ) ≤ (1+s.child.r)*s.child.i*s.child.r^k) := by
      simpa only [child, pow_succ', mul_assoc] using h
    obtain ⟨n,hn⟩ := ih s.child h'
    refine ⟨n+1, ?_⟩
    rintro (_|m) hm
    · omega
    · simp only [approx, layer, erode, jump, flip, mem_union, Set.mem_sdiff, hn m (by omega)]

lemma stable (x : Triple) : ∃ n : ℕ, ∀ m ≥ n, x ∈ s.approx m ↔ x ∈ s.approx n := by
  by_cases hx : 0 < (x.1:ℝ)
  · have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one s.hr.le
      (show s.r < 1 by linarith [s.hr'])).const_mul ((1+s.r)*s.i)
    rw [mul_zero] at hlim
    obtain ⟨k,hk⟩ := (hlim.eventually (gt_mem_nhds hx)).exists
    exact s.stable_aux x k (fun h => not_le.mpr hk h.2)
  · exact s.stable_aux x 0 (fun h => hx h.1)

lemma mem_rule {x : Triple} {n : ℕ} (h : ∀ m ≥ n, x ∈ s.approx m ↔ x ∈ s.approx n) :
    x ∈ s.rule ↔ x ∈ s.approx n := by
  simp only [rule, mem_iUnion, mem_iInter]
  exact ⟨fun ⟨k,hk⟩ => (h (max n k) (le_max_left _ _)).mp (hk _ (le_max_right _ _)),
    fun hn => ⟨n,fun m hm => (h m hm).mpr hn⟩⟩

/-- This is an exact recurrence, even for triples containing zeros. -/
lemma rule_eq : s.rule = s.layer s.child.rule := by
  ext x
  obtain ⟨n,hn⟩ := s.child.stable x
  have h : ∀ m ≥ n+1, x ∈ s.approx m ↔ x ∈ s.approx (n+1) := by
    rintro (_|m) hm
    · omega
    · simp only [approx, layer, erode, jump, flip, mem_union, Set.mem_sdiff, hn m (by omega)]
  rw [s.mem_rule h]
  simp only [approx, layer, erode, jump, flip, mem_union, Set.mem_sdiff, s.child.mem_rule hn]

/-- Combining the two moments makes the tail error invariant. -/
def err := J s.rule - 2*s.i*M s.rule + 2/3*s.i*(s.L:ℝ)^3 - coeff s.r/2*s.i^4

set_option maxHeartbeats 800000 in
lemma err_eq : s.err = s.child.err := by
  have ha := flip_sub s.A s.child.rule
  have hb := jump_sub s.ab ha
  have hs : s.child.rule ⊆ cube s.A := s.child.rule_sub
  unfold err
  rw [s.rule_eq, layer, erode_J hb, erode_M s.bl hb, jump_J s.ab ha, jump_M s.ab ha,
    flip_J s.child.rule_meas hs, flip_M s.child.rule_meas hs]
  simp only [show s.child.i = s.i*s.r from rfl, show s.child.r = s.r from rfl,
    show s.child.L = s.A from rfl, A, B, coeff]
  field_simp
  ring

lemma err_bound : |s.err| ≤ (4+|coeff s.r|)*(s.L:ℝ)^4 := by
  obtain ⟨hm,hm',hj,hj'⟩ := mass_bounds s.rule_sub
  have hi := s.hi
  have hL := s.L.2.1
  have hil : s.i ≤ (s.L:ℝ) := by
    have ha := s.ab_le.trans s.fit
    nlinarith [mul_nonneg s.hr.le hi]
  have h1 : s.i * M s.rule ≤ (s.L:ℝ)^4 :=
    calc
      _ ≤ (s.L:ℝ) * (s.L:ℝ)^3 := mul_le_mul hil hm' hm hL
      _ = _ := by ring
  have h2 : s.i * (s.L:ℝ)^3 ≤ (s.L:ℝ)^4 := by
    rw [show (s.L:ℝ)^4 = (s.L:ℝ)*(s.L:ℝ)^3 by ring]
    exact mul_le_mul_of_nonneg_right hil (by positivity)
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi hil 4) (abs_nonneg (coeff s.r))
  have h4 := mul_le_mul_of_nonneg_right (le_abs_self (coeff s.r)) (pow_nonneg hi 4)
  have h5 := mul_le_mul_of_nonneg_right (neg_le_abs (coeff s.r)) (pow_nonneg hi 4)
  unfold err
  apply abs_le.mpr
  constructor <;> linarith [mul_nonneg hi hm, mul_nonneg hi (pow_nonneg hL 3),
    pow_nonneg hL 4, mul_nonneg (abs_nonneg (coeff s.r)) (pow_nonneg hL 4)]

lemma geometric_bound (n : ℕ) :
    |s.err| ≤ (4+|coeff s.r|)*((1+s.r)*s.i*s.r^n)^4 := by
  induction n generalizing s with
  | zero =>
    rw [s.err_eq, pow_zero, mul_one]
    exact s.child.err_bound
  | succ n ih =>
    rw [s.err_eq]
    simpa only [child, pow_succ', mul_assoc] using ih s.child

theorem cost : J s.rule - 2*s.i*M s.rule =
    -2/3*s.i*(s.L:ℝ)^3 + coeff s.r/2*s.i^4 := by
  have hlim := (((tendsto_pow_atTop_nhds_zero_of_lt_one s.hr.le
    (show s.r < 1 by linarith [s.hr'])).const_mul ((1+s.r)*s.i)).pow 4).const_mul
      (4+|coeff s.r|)
  have h := ge_of_tendsto' hlim s.geometric_bound
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, abs_nonpos_iff] at h
  unfold err at h
  linarith

end Stage
end Colouring.Tree
