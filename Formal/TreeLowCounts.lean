module

public import TreeLowAreas

@[expose] public section


/-! F04. Decompose a triple by the first inserted position.
For adjacent triples the first and fourth positions are excluded,
and a single term of the triple expansion survives. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Collapse
open Colouring.Tree

variable {f : Rule} {s : I} {τ α : ℝ}

def low (f : Rule) (s : I) (α : ℝ) (x : I) := (((t f:ℝ)+α)/s)*start s x
def leftTerm (f : Rule) (s : I) (α : ℝ) :=
  (exL f s).indicator (fun p => lowWeight f s α p.1*lowWeight f s α p.2)

lemma low_out (f : Rule) (α : ℝ) {x : I} (hx : s ≤ x) : low f s α x = 0 := by
  rw [low,start_out hx,mul_zero]

lemma weight_split (f : Rule) (s : I) (α : ℝ) (x : I) :
    lowWeight f s α x = old f x + low f s α x := rfl

lemma low_ne {x : I} (h : low f s α x ≠ 0) : x < s :=
  lt_of_not_ge fun hx => h (low_out f _ hx)

lemma old_ne {x : I} (h : old f x ≠ 0) : t f ≤ x :=
  le_of_not_gt fun hx => h (old_out hx)

lemma weighted_first (a : Onset τ f) (hs : (s:ℝ) = 1-τ) (α : ℝ) :
    ∀ᵐ p : T, low f s α p.1 * (lowWeight f s α p.2.1 * lowWeight f s α p.2.2) * bits f p =
      low f s α p.1 * leftTerm f s α p.2 := by
  filter_upwards [first_action a hs,exL_full a hs,first_flat a hs,
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae
      ((Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae (volume.ae_ne (0:I)))]
    with p hp he hf hi
  by_cases h : p.2 ∈ exL f s
  · rw [leftTerm,indicator_of_mem h,bits,indicator_of_mem (show p ∈ event f from he h),
      Pi.one_apply,mul_one]
  rw [leftTerm,indicator_of_notMem h,mul_zero]
  by_cases hl : low f s α p.1 = 0
  · rw [hl,zero_mul,zero_mul]
  by_cases hv : lowWeight f s α p.2.1 = 0
  · rw [hv,zero_mul,mul_zero,zero_mul]
  have hno : p ∉ event f := by
    intro e
    obtain ⟨hb,hy⟩ := (hp (low_ne hl)).mp e
    apply h
    rcases lt_or_ge p.2.1 s with hc|hc
    · exact Or.inl ⟨hc,(hf hc).symm.trans_lt hy⟩
    have hg : t f ≤ p.2.1 := by
      apply old_ne
      rwa [weight_split,low_out f α hc,add_zero] at hv
    have hq := lowerCut_le_upperTrace f (lt_of_le_of_ne p.2.1.2.1 hi.symm)
    exact Or.inr ⟨hg,hb,hq.trans_lt hy,hy⟩
  rw [bits,indicator_of_notMem hno,mul_zero]

lemma weighted_center (a : Onset τ f) (hs : (s:ℝ) = 1-τ) (α : ℝ) :
    ∀ᵐ p : T, old f p.1 * low f s α p.2.1 * bits f p =
      old f p.1 * low f s α p.2.1 := by
  filter_upwards [exR_full a hs,
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure (I × I)))).ae (volume.ae_ne (t f))]
    with p hp hx
  by_cases hl : low f s α p.2.1 = 0
  · rw [hl,mul_zero,zero_mul]
  by_cases ho : old f p.1 = 0
  · rw [ho,zero_mul,zero_mul]
  have h : p ∈ event f := hp ⟨lt_of_le_of_ne (α := I) (old_ne ho) hx.symm,low_ne hl⟩
  rw [bits,indicator_of_mem h,Pi.one_apply,mul_one]

lemma weighted_last (a : Onset τ f) (hs : (s:ℝ) = 1-τ) (α : ℝ) :
    ∀ᵐ p : T, old f p.2.1 * low f s α p.2.2 * bits f p = 0 := by
  obtain ⟨h₁,h₂⟩ := cross_data a hs
  filter_upwards [past_spectator h₁ h₂.flat] with p hp
  by_cases hl : low f s α p.2.2 = 0
  · rw [hl,mul_zero,zero_mul]
  by_cases ho : old f p.2.1 = 0
  · rw [ho,zero_mul,zero_mul]
  have h : p ∉ event f := fun e => (old_ne ho).not_gt ((hp (low_ne hl)).mp e).1
  rw [bits,indicator_of_notMem h,mul_zero]

lemma mean_terms (a : Onset τ f) (hs : (s:ℝ) = 1-τ) (α : ℝ) :
    ∀ᵐ p : T, power₃ (lowWeight f s α) p * bits f p =
      power₃ (old f) p * bits f p +
      low f s α p.1 * leftTerm f s α p.2 +
      old f p.1 * (low f s α p.2.1 * lowWeight f s α p.2.2) := by
  filter_upwards [weighted_first a hs α,weighted_center a hs α,weighted_last a hs α]
    with p hl hc hr
  have hc' := congrArg (· * lowWeight f s α p.2.2) hc
  have hr' := congrArg (· * old f p.1) hr
  simp only [power₃,weight_split] at hl hc' hr' ⊢
  linarith only [hl,hc',hr']

lemma joint_terms (a : Onset τ f) (hs : (s:ℝ) = 1-τ) (α : ℝ) :
    ∀ᵐ p : Tree.Quad, power₄ (lowWeight f s α) p * coll f p =
      power₄ (old f) p * coll f p +
      old f p.1 * (low f s α p.2.1 * leftTerm f s α p.2.2) := by
  have h := (mean_terms a hs α).and (first_product_zero a.alt a.response)
  filter_upwards [left_projection.quasiMeasurePreserving.ae (weighted_center a hs α),
    left_projection.quasiMeasurePreserving.ae (weighted_last a hs α),
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae h] with p hc hr hp
  have hu : low f s α p.1 * coll f p = 0 := by
    by_cases hl : low f s α p.1 = 0
    · rw [hl,zero_mul]
    by_cases he : left p ∈ event f
    · have hno : p.2 ∉ event f :=
        hp.2 p.1 ((show (p.1:ℝ) < s from low_ne hl).trans_eq hs) he
      simp [coll,bits,hno]
    simp [coll,bits,he]
  have hu' := congrArg (· * power₃ (lowWeight f s α) p.2) hu
  have hm := congrArg (· * (old f p.1 * bits f (left p))) hp.1
  have hc' := congrArg (· * leftTerm f s α p.2.2) hc
  have hr' := congrArg (· * (old f p.1 * lowWeight f s α p.2.2.2)) hr
  change lowWeight f s α p.1 * power₃ (lowWeight f s α) p.2 * coll f p =
    old f p.1 * power₃ (old f) p.2 * coll f p + _
  rw [weight_split]
  simp only [coll,left] at hu' hm hc' hr' ⊢
  linarith only [hu',hm,hc',hr']

end Colouring.Continuum.Collapse
#print axioms Colouring.Continuum.Collapse.mean_terms
#print axioms Colouring.Continuum.Collapse.joint_terms
