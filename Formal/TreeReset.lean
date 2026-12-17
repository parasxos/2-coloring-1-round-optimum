module

public import TreeLowFormula

@[expose] public section


/-!
F04 and F05. Reset every ordered pair from the initial class into
the extra interval. The simultaneous change in overlapping windows
is computed before integration. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Collapse
open Colouring.Tree

variable {f : Rule} {s : I} {τ : ℝ}

def resetSet (f : Rule) (s : I) := Iio s ×ˢ Ico (t f) (q f)

def reset (f : Rule) (s : I) :=
  PairStep.patch (resetSet f s) f (fun _ => true) (fun _ => false)

lemma reset_meas (hf : Measurable f) (s : I) : Measurable (reset f s) :=
  PairStep.patch_meas (measurableSet_Iio.prod measurableSet_Ico)
    hf measurable_const measurable_const

lemma reset_one {p : T} (h : p.2 ∈ resetSet f s) : bits (reset f s) p = 1 := by
  have he : p ∈ event (reset f s) := by
    change reset f s p = true
    simp [reset,PairStep.patch,h]
  exact indicator_of_mem he _

lemma reset_zero (a : Onset τ f) (hs : (s:ℝ) = 1-τ) {p : T}
    (h : (p.1,p.2.1) ∈ resetSet f s) : bits (reset f s) p = 0 := by
  have h' : p.2 ∉ resetSet f s := fun e => (lt_trans e.1 (t_above a hs)).not_ge h.2.1
  have he : p ∉ event (reset f s) := by
    change reset f s p ≠ true
    simp [reset,PairStep.patch,h,h']
  exact indicator_of_notMem he _

lemma reset_other {p : T} (h : p.2 ∉ resetSet f s) (h' : (p.1,p.2.1) ∉ resetSet f s) :
    bits (reset f s) p = bits f p := by
  cases h₀ : f p <;> simp [bits,event,indicator,reset,PairStep.patch,h,h',h₀]

lemma support_old {α : ℝ} {x : I} (h : lowWeight f s α x ≠ 0) :
    x < s ∨ t f ≤ x := by
  rcases lt_or_ge x s with hx|hx
  · exact Or.inl hx
  right
  apply old_ne
  rwa [weight_split,low_out f _ hx,add_zero] at h

lemma pre_reset (a : Onset τ f) (hs : (s:ℝ) = 1-τ) (α : ℝ) :
    ∀ᵐ p : T, lowWeight f s α p.1 ≠ 0 → p.2.1 < s → p.2.2 < q f →
      bits f p = old f p.1 := by
  filter_upwards [first_action a hs,first_flat a hs,exR_full a hs,
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure (I × I)))).ae (volume.ae_ne (t f))]
    with p hp hf hr hx
  intro hu hi hy
  rcases support_old hu with h|h
  · have he : p ∉ event f := fun e => hy.not_ge ((hf hi).symm.trans_le ((hp h).mp e).2.le)
    rw [bits,indicator_of_notMem he,old_out (lt_trans h (t_above a hs))]
  have he : p ∈ event f := hr ⟨lt_of_le_of_ne (α := I) h hx.symm,hi⟩
  rw [bits,indicator_of_mem he,Pi.one_apply,old_mem h]

lemma reset_joint_ae (a : Onset τ f) (hs : (s:ℝ) = 1-τ) (α : ℝ) :
    let w := lowWeight f s α
    ∀ᵐ p : Tree.Quad, power₄ w p*coll (reset f s) p - power₄ w p*coll f p =
      old f p.1 * (power₃ w p.2*bits (reset f s) p.2 - power₃ w p.2*bits f p.2) := by
  intro w
  filter_upwards [left_projection.quasiMeasurePreserving.ae (pre_reset a hs α),
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae
      (first_product_zero a.alt a.response),
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae
      (pre_reset a hs α)] with p hp hz hp₂
  have hz' (h : (p.1,p.2.1) ∈ resetSet f s) : coll f p = 0 := by
    by_cases he : left p ∈ event f
    · have h' : p.2 ∉ event f :=
        hz _ ((show (p.1:ℝ) < s from h.1).trans_eq hs) he
      simp [coll,bits,h']
    simp [coll,bits,he]
  have hw : w p.1 * old f p.1 = old f p.1 := by
    rcases lt_or_ge p.1 (t f) with h|h
    · rw [old_out h,mul_zero]
    rw [show w p.1 = 1 from lowWeight_high a hs α h,one_mul]
  have hp' (hi : p.2.1 < s) (hy : p.2.2.1 < q f) :
      w p.1*bits f (left p) = old f p.1 := by
    by_cases h : w p.1 = 0
    · rw [← hw,h,zero_mul,zero_mul]
    rw [hp h hi hy]; exact hw
  change w p.1*power₃ w p.2*coll (reset f s) p - w p.1*power₃ w p.2*coll f p = _
  by_cases h : (p.2.1,p.2.2.1) ∈ resetSet f s
  · have e := reset_zero a hs (p := p.2) h
    have hu := hp' h.1 h.2.2
    rw [coll,coll,e]
    linear_combination -(power₃ w p.2*bits f p.2) * hu
  have er : power₃ w p.2*bits (reset f s) p.2 = power₃ w p.2*bits f p.2 ∨
      (p.2.1 < s ∧ p.2.2.1 < q f) := by
    by_cases h' : p.2.2 ∈ resetSet f s
    · by_cases hw' : w p.2.1 = 0
      · left; simp [power₃,hw']
      rcases support_old (show lowWeight f s α p.2.1 ≠ 0 from hw') with hy|hy
      · exact Or.inr ⟨hy,(lt_trans h'.1 (t_above a hs)).trans_le a.orient⟩
      left
      rw [reset_one h',hp₂ hw' h'.1 h'.2.2,old_mem hy]
    exact Or.inl (congrArg _ (reset_other h' h))
  rcases er with er|⟨hi,hy⟩
  · rw [er,sub_self,mul_zero]
    by_cases hl : (p.1,p.2.1) ∈ resetSet f s
    · rw [hz' hl,coll,reset_zero a hs (p:=left p) hl]
      ring
    rw [coll,coll,reset_other (p:=left p) h hl]
    linear_combination (w p.1*bits f (left p))*er
  have hx : (p.1,p.2.1) ∉ resetSet f s := fun hu => (lt_trans hi (t_above a hs)).not_ge hu.2.1
  have hu := hp' hi hy
  rw [coll,coll,reset_other (p:=left p) h hx]
  linear_combination (power₃ w p.2*(bits (reset f s) p.2 - bits f p.2)) * hu

end Colouring.Continuum.Collapse
