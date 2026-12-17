module

public import Ends

@[expose] public section


/-! P14. Use the actual endpoint pair table in all four placements.
The two cut guards are consequences of the selected rule. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Ends
open Collapse Hessian
variable {f : Rule} {s m : I}

def pay (f : Rule) := Tree.payoff 1 (event f)

lemma pay_bd (hf : Measurable f) : Bounded (pay f) := by
  have he : pay f = fun p => raw f p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    funext fun p => (raw_pay f p).symm
  rw [he]; exact raw_bd hf

lemma pay_eq (f : Rule) (a b c d : I) :
    pay f (a,b,c,d) = (turnOn (f (a,b,c)) (f (b,c,d)):ℝ) - value f := by
  unfold pay
  rw [← raw_pay]
  simp only [raw,W,bits,event,turnOn,indicator]
  cases ha : f (a,b,c) <;> cases hb : f (b,c,d) <;> simp [ha,hb]

def inserts (f : Rule) (x a b c : I) :=
  pay f (x,a,b,c) + pay f (a,x,b,c) + pay f (a,b,x,c) + pay f (a,b,c,x)

def score (f : Rule) (x : I) (i j k : Bool) :=
  (count (decide (lowerCut f < x)) (decide (lowerCut (flipOuter f) < x))
    (decide (highRank f < x)) (decide (highRank (flipOuter f) < x)) i j k:ℝ) - 4*value f

namespace Pins
variable (h : Pins f s m)
include h

lemma all_scores (x : I) : all₈ (score f x) = 12 - 32*value f := by
  have hl : lowerCut f ≤ highRank f := upper_cut_ge h.sel.meas h.sel.alt h.sel.min
  have hr : lowerCut (flipOuter f) ≤ highRank (flipOuter f) :=
    upper_cut_ge (flipOuter_meas h.sel.meas) (flipOuter_alt h.sel.alt)
      (flipOuter_minimal h.sel.meas h.sel.min)
  have he := twelve (decide (lowerCut f < x)) (decide (lowerCut (flipOuter f) < x))
    (decide (highRank f < x)) (decide (highRank (flipOuter f) < x))
    (fun hx => decide_eq_true (hl.trans_lt (of_decide_eq_true hx)))
    (fun hx => decide_eq_true (hr.trans_lt (of_decide_eq_true hx)))
  have hh := congrArg (Nat.cast : ℕ → ℝ) he
  unfold all₈ at hh
  push_cast at hh
  unfold all₈ score
  linarith only [hh]

lemma fixed_bit {a b c : I} (hp : pattern f s a b c)
    (ha : mark s a ≠ 0) (hb : mark s b ≠ 0) (hc : mark s c ≠ 0) :
    f (a,b,c) = fixed (tag s a) (tag s b) (tag s c) := by
  have hr : lowerCut (flipOuter f) ≤ highRank (flipOuter f) :=
    upper_cut_ge (flipOuter_meas h.sel.meas) (flipOuter_alt h.sel.alt)
      (flipOuter_minimal h.sel.meas h.sel.min)
  rw [(hp ha hb).1,h.tag_cut hc (h.st.trans h.sel.orient) h.qm,
    h.tag_cut hc (h.st.trans hr) (show highRank (flipOuter f) ≤ m from h.Mm)]
  rfl

theorem insert_eq :
    ∀ᵐ p : Tree.Quad, mark s p.2.1 ≠ 0 → mark s p.2.2.1 ≠ 0 → mark s p.2.2.2 ≠ 0 →
      inserts f p.1 p.2.1 p.2.2.1 p.2.2.2 =
        score f p.1 (tag s p.2.1) (tag s p.2.2.1) (tag s p.2.2.2) := by
  have pa : MeasurePreserving (Prod.snd : Tree.Quad → T) volume volume :=
    measurePreserving_snd
  have l : MeasurePreserving (fun p : Tree.Quad => (p.1,p.2.1,p.2.2.1)) volume volume :=
    (MeasurePreserving.id volume).prod ((MeasurePreserving.id volume).prod measurePreserving_fst)
  have r : MeasurePreserving (fun p : Tree.Quad => (p.1,p.2.2.1,p.2.2.2)) volume volume :=
    (MeasurePreserving.id volume).prod measurePreserving_snd
  have rot : MeasurePreserving (fun p : T => (p.2.1,p.2.2,p.1)) volume volume :=
    volume_preserving_prodAssoc.comp Measure.measurePreserving_swap
  filter_upwards [pa.quasiMeasurePreserving.ae h.patterns,
    (rot.comp l).quasiMeasurePreserving.ae h.patterns,
    (rot.comp r).quasiMeasurePreserving.ae h.patterns] with p ha hb hc hi hj hk
  rcases p with ⟨x,a,b,c⟩
  change pattern f s a b c at ha
  change pattern f s a b x at hb
  change pattern f s b c x at hc
  change mark s a ≠ 0 at hi
  change mark s b ≠ 0 at hj
  change mark s c ≠ 0 at hk
  change inserts f x a b c = score f x (tag s a) (tag s b) (tag s c)
  obtain ⟨ab,ba,ac⟩ := hb hi hj
  obtain ⟨bc,cb,bd⟩ := hc hj hk
  simp only [inserts,pay_eq,score,count,h.fixed_bit ha hi hj hk,ab,ba,ac,bc,cb,bd,Nat.cast_add]
  ring

#print axioms insert_eq
end Pins
end Colouring.Continuum.Ends
