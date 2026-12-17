module

public import LargeCut

@[expose] public section


/-! A12. The trial leaves the first argument on the band fixed, and
its only variable positions are HHH, HHX and HXX. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Hessian Strip
open Colouring.Tree (both)
open Collapse (Bounded bbits)
variable {f g h : Rule} {e X s m l i y z : I} {r w x : I}

variable {d : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Prefix f g h l p)

include a b c
theorem trial_support (hd : edge g ≤ d) (r : I) :
    ∀ᵐ v : T, trial g h d r v ≠ h v → v.1 ∈ Ioo (lowerCut g) r ∧
      v.2.1 ∈ Ioo (lowerCut (flipOuter g)) r ∧ v.2.2 ∈ Ioo (lowerCut (flipOuter g)) r ∧
      (v.2.1 < lowerCut g → v.2.2 < lowerCut g) := by
  have mp : MeasurePreserving (fun v:T => (v.1,v.2.1)) volume volume :=
    measurePreserving_fst.comp volume_preserving_prodAssoc.symm
  have mz : MeasurePreserving (fun v:T => v.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  have my : MeasurePreserving (fun v:T => v.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  have hq := (left_core a.term.sel).trans_le hd
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne d),c.idle,c.lower_pin a,Split.exterior (OneFlat.flat a b) hd,
    mp.quasiMeasurePreserving.ae (Terminal.graph_null (upperTrace_mono a.flat.alt).measurable),
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g)),
    my.quasiMeasurePreserving.ae (volume.ae_ne d),mz.quasiMeasurePreserving.ae (volume.ae_ne d),
    mz.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g)),
    mz.quasiMeasurePreserving.ae (OneFlat.upper_fill a b), high_fill a]
    with v hx' he hp hu hn hx hy hz hq' ho hf hv
  have hs : v ∈ ringSet g d r := by
    by_contra ht
    exact hv (by simp [trial,ht])
  obtain ⟨h₁,h₂,h₃⟩ := hs.1
  have hc : d<v.1 ∨ d<v.2.1 ∨ d<v.2.2 := by
    by_contra! h
    exact hs.2 ⟨⟨h₁.1,lt_of_le_of_ne h.1 hx'⟩,⟨h₂.1,lt_of_le_of_ne h.2.1 hy⟩,
      h₃.1,lt_of_le_of_ne h.2.2 hz⟩
  have test : (h v ≠ true ↔ v ∈ selected g d r) → False := by
    intro ht
    have hu := (trial_eq (h:=h) hs).trans ht.symm
    apply hv
    cases hj : trial g h d r v <;> cases hk : h v <;> simp [hj,hk] at hu ⊢
  have hxq : lowerCut g < v.1 := by
    rcases lt_or_gt_of_ne hx with hl|hl
    · exfalso
      apply test
      have ha' := hc.resolve_left (hl.trans hq).not_gt
      rcases lt_or_gt_of_ne hy with hj|hj
      · have hb := ha'.resolve_left hj.not_gt
        rw [he (.inl (fun h => hl.not_gt h.1)),ne_eq,hu hl hb]
        refine ⟨fun h => .inr ⟨⟨⟨⟨h₁.1,hl⟩,lt_of_le_of_ne (le_of_not_gt h) hn.symm⟩,h₂.2⟩,
          hb,h₃.2⟩,?_⟩
        rintro (h|h)
        · exact (hj.not_gt h.2.1.1).elim
        exact h.1.1.2.not_gt
      have hpin : σ (firstLow f) < v.2.1 := by rw [OneFlat.end_cut a b]; exact hd.trans_lt hj
      refine iff_of_true (hp hl hpin) ?_
      rcases lt_or_gt_of_ne hz with hk|hk
      · exact .inl ⟨h₁,⟨hj,h₂.2⟩,h₃.1,hk⟩
      exact .inr ⟨⟨⟨⟨h₁.1,hl⟩,(show upperTrace g v.1 ≤ edge g from
        a.flat.cap _ hl).trans_lt (hd.trans_lt hj)⟩,h₂.2⟩,hk,h₃.2⟩
    exact hl
  refine ⟨⟨hxq,h₁.2⟩,h₂,h₃,fun hj => lt_of_le_of_ne (le_of_not_gt fun hk => ?_) hq'⟩
  apply test
  refine iff_of_false (fun h => h ?_) ?_
  · rw [he (.inl (fun h => hj.not_gt h.2.1))]
    rcases hc with h|h|h
    · exact hf ((sub_le_sub_left (show t g≤q g from a.term.sel.orient) 1).trans_lt
        (show 1-t g < (v.1:ℝ) from hd.trans_lt h)) hj hk
    · exact ((hj.trans hq).not_gt h).elim
    exact ho (hd.trans_lt h) _ hj _ ((lowerCut g).2.1.trans_lt hxq)
  rintro (h|h)
  · exact (hj.trans hq).not_gt h.2.1.1
  exact hxq.not_gt h.1.1.1.2

#print axioms trial_support
end Colouring.Continuum.Large
