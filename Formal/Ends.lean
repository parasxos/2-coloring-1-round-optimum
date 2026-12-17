module

public import LowTable
public import StrictKernelFields

@[expose] public section


/-! P14. Each placement of the unmarked rank has two neighboring
outputs. Count transitions from false to true. At every ordinary
rank there are exactly twelve transitions over the 32 choices. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Ends
open Collapse
variable {f : Rule} {s m : I}

def mark (s : I) (x : I) := (Iio s).indicator (1 : I→ℝ) x +
    (Ioi (σ s)).indicator (1 : I→ℝ) x

lemma mark_bd (s : I) : Bounded (mark s) :=
  (Bounded.one.indicator measurableSet_Iio).add (Bounded.one.indicator measurableSet_Ioi)

def tag (s x : I) : Bool := decide (σ s < x)
def respR (q M i j : Bool) : Bool := if i then (if j then M else true) else (if j then false else q)
def respC (q t i j : Bool) : Bool := if i then (j || !t) else (j && !q)
def respL (t L i j : Bool) : Bool := if i then (if j then L else false) else (if j then true else t)
def fixed (i j k : Bool) := respR k k i j
def turnOn (i j : Bool) : ℕ := if !i && j then 1 else 0
def count (q t L M i j k : Bool) : ℕ :=
  turnOn (respL t L i j) (fixed i j k) +
  turnOn (respC q t i j) (respL t L j k) +
  turnOn (respR q M i j) (respC q t j k) +
  turnOn (fixed i j k) (respR q M j k)

def all₈ {X : Type} [Add X] (g : Bool → Bool → Bool → X) :=
  ((g false false false + g false false true) + (g false true false + g false true true)) +
  ((g true false false + g true false true) + (g true true false + g true true true))

lemma twelve : ∀ q t L M : Bool, (L = true → q = true) → (M = true → t = true) → all₈ (count q t L M) = 12 := by decide +kernel

structure Pins (f : Rule) (s m : I) : Prop where
  sel : Selected f
  pairs : TradeTable f s m
  len : s ≤ σ m
  qm : lowerCut f ≤ m
  tm : lowerCut (flipOuter f) ≤ m
  Lm : upperCut f ≤ (m:ℝ)
  Mm : upperCut (flipOuter f) ≤ (m:ℝ)
  st : s ≤ lowerCut (flipOuter f)

namespace Pins
variable (h : Pins f s m)
include h

lemma sm : s ≤ m := h.st.trans h.tm
lemma ms : m ≤ σ s := by rw [← unitInterval.symm_le_symm,unitInterval.symm_symm]; exact h.len

lemma case_mark {x : I} (hx : mark s x ≠ 0) :
    (x < s ∧ tag s x = false) ∨ (m < x ∧ tag s x = true) := by
  by_cases k : σ s < x
  · exact .inr ⟨h.ms.trans_lt k,decide_eq_true k⟩
  refine .inl ⟨?_,decide_eq_false k⟩
  by_contra e
  exact hx (by simp [mark,indicator,k,e])

lemma tag_cut {x w : I} (hx : mark s x ≠ 0) (hs : s ≤ w) (hm : w ≤ m) :
    decide (w < x) = tag s x := by
  rcases h.case_mark hx with ⟨l,e⟩|⟨l,e⟩
  · rw [decide_eq_false (l.trans_le hs).not_gt,e]
  rw [decide_eq_true (hm.trans_lt l),e]

def pattern (f : Rule) (s i j x : I) : Prop :=
  mark s i ≠ 0 → mark s j ≠ 0 →
    f (i,j,x) = respR (decide (lowerCut f < x)) (decide (highRank (flipOuter f) < x))
      (tag s i) (tag s j) ∧
    f (x,i,j) = respL (decide (lowerCut (flipOuter f) < x)) (decide (highRank f < x))
      (tag s i) (tag s j) ∧
    f (i,x,j) = respC (decide (lowerCut f < x)) (decide (lowerCut (flipOuter f) < x))
      (tag s i) (tag s j)

lemma patterns : ∀ᵐ p:T, pattern f s p.1 p.2.1 p.2.2 := by
  have mx : MeasurePreserving (fun p : T => p.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  filter_upwards [h.pairs,mx.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut f)),
    mx.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut (flipOuter f)))]
    with p hp hq ht hi hj
  have eq : ¬ lowerCut f < p.2.2 ↔ p.2.2 < lowerCut f :=
    ⟨fun l => lt_of_le_of_ne (le_of_not_gt l) hq,fun l => l.not_gt⟩
  have et : ¬ lowerCut (flipOuter f) < p.2.2 ↔ p.2.2 < lowerCut (flipOuter f) :=
    ⟨fun l => lt_of_le_of_ne (le_of_not_gt l) ht,fun l => l.not_gt⟩
  rcases h.case_mark hi with ⟨l,u⟩|⟨l,u⟩ <;> rcases h.case_mark hj with ⟨r,v⟩|⟨r,v⟩
  · obtain ⟨a,b,c⟩ := hp.1 l r
    refine ⟨Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_⟩ <;> simp [u,v,respR,respL,respC,a,b,c]
  · obtain ⟨a,b,c⟩ := hp.2.1 l r
    refine ⟨Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_⟩ <;> simp [u,v,respR,respL,respC,a,b,c,eq]
  · obtain ⟨a,b,c⟩ := hp.2.2.1 l r
    refine ⟨Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_⟩ <;> simp [u,v,respR,respL,respC,a,b,c,et]
  · obtain ⟨a,b,c⟩ := hp.2.2.2 l r
    refine ⟨Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_⟩ <;> simp [u,v,respR,respL,respC,a,b,c]

#print axioms patterns
end Pins
end Colouring.Continuum.Ends
