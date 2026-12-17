module

public import SharpLargeMove

@[expose] public section


/-! A12 §6. Transfer from the residual rule to its representative
for each rank substitution, eventually along sequences approaching the endpoint. -/
open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip

variable {f g h : Rule} {e X s m l y z ξ i j r x x₀ : I} {p : Blocks}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Prefix f g h l p) (d : Active f g l) (hr : Zone g l r) {v:T}

structure Legal (g h : Rule) (l r i : I) (v : T) : Prop where
  same : v.2.1∈Y l r → v.2.2∈Y l r → g (v.1,i,v.2.2)=g v
  wing : v.2.1∈Y l r → v.2.2∈Strip.band g → g (i,v.2.1,v.2.2)≠true ∧ g (v.1,i,v.2.2)≠true
  left : h (i,v.2.1,v.2.2)=g (i,v.2.1,v.2.2)
  mid : h (v.1,i,v.2.2)=g (v.1,i,v.2.2)
  right : h (v.1,v.2.1,i)=g (v.1,v.2.1,i)

include a b c d hr
lemma step_last (hv : Regular g h l r v) (hz : v.2.2∈Y l r) :
    ∃ w:I, w<σ l ∧ ∀ i:I, i∈Y l r → w < i →
      (v.2.1∈Y l r → g (v.1,i,v.2.2)=g v) → StepG g h l r i v := by
  have hw := hv.inside
  have hm := in_ring hw a.term.sel.orient (Or.inr (Or.inr hz))
  have ht : trial g h r (σ l) v=true := (target hm hw.1.1).mpr (fun e => hz.1.not_gt e.2)
  obtain ⟨w,hw',he⟩ := last_limit a d hw.1 hw.2.1.2
  refine ⟨w,hw',fun i hi hi' hp => ?_⟩
  have hh : g (upd l r i v.1,v.2.1,v.2.2)=g v := by
    by_cases hx : v.1∈Y l r
    · rw [upd_in hx]
      exact (high_ends a b c d hr hi hw.2.1.2 hz).trans (high_ends a b c d hr hx hw.2.1.2 hz).symm
    rw [upd,ite_eq_right hx]
  have hq : g (v.1,upd l r i v.2.1,v.2.2)=g v := by
    by_cases hy : v.2.1∈Y l r
    · rw [upd_in hy];exact hp hy
    rw [upd,ite_eq_right hy]
  unfold StepG
  rw [upd_in hz,bits_same hh,bits_same hq,bits_same ((he i hi').trans ht.symm)]
  by_cases h₀ : g v=true
  · rw [bits_same (ht.trans h₀.symm)]
    exact Move.none rfl
  exact Move.last hw.1 hw.2.1 hz (hv.last hz h₀).1 (hv.last hz h₀).2

lemma step_of_regular (hv : Regular g h l r v) :
    ∃ w:I, w<σ l ∧ ∀ i:I, i∈Y l r → w < i → Legal g h l r i v → Step g h l r i v := by
  have hh : ∃ w:I, w<σ l ∧ ∀ i:I, i∈Y l r → w < i → Legal g h l r i v → StepG g h l r i v := by
    rcases lt_or_gt_of_ne hv.zr with hz|hz
    · rcases lt_or_gt_of_ne hv.yr with hy|hy
      · obtain ⟨w,hw,hh⟩ := step_prior a b d hr hv hy hz
        exact ⟨w,hw,fun i hi hi' _ => hh i hi hi'⟩
      have hy' : v.2.1∈Y l r := ⟨hy,hv.inside.2.1.2⟩
      obtain ⟨w,hw,hh⟩ := step_center a b d hr hv hy' hz
      exact ⟨w,hw,fun i hi hi' h => hh i hi hi' (h.wing hy')⟩
    have hz' : v.2.2∈Y l r := ⟨hz,hv.inside.2.2.2⟩
    obtain ⟨w,hw,hh⟩ := step_last a b c d hr hv hz'
    exact ⟨w,hw,fun i hi hi' h => hh i hi hi' (fun hy => h.same hy hz')⟩
  obtain ⟨w,hw,hh⟩ := hh
  refine ⟨w,hw,fun i hi hi' h₀ => ?_⟩
  have hl : h (upd l r i v.1,v.2.1,v.2.2)=g (upd l r i v.1,v.2.1,v.2.2) := by
    unfold upd;split;exact h₀.left;exact hv.base
  have hm : h (v.1,upd l r i v.2.1,v.2.2)=g (v.1,upd l r i v.2.1,v.2.2) := by
    unfold upd;split;exact h₀.mid;exact hv.base
  have hn : h (v.1,v.2.1,upd l r i v.2.2)=g (v.1,v.2.1,upd l r i v.2.2) := by
    unfold upd;split;exact h₀.right;exact hv.base
  unfold Step
  rw [bits_same hv.base,bits_same hl,bits_same hm,bits_same hn]
  exact hh i hi hi' h₀

#print axioms step_of_regular
end Colouring.Continuum.Large
