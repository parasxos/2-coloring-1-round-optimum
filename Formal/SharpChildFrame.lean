module

public import SharpChildRaw
public import TreeWeightedEdges

@[expose] public section


/-! W10. Assemble the two edge estimates together with the actual
shell trial, without choosing an orientation. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large WeightedLayer Localize.Child
variable {f g h : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

abbrev projL (g:Rule) (l:I) := dil g l*plateauLength (residual g l)
abbrev projR (g:Rule) (l:I) := dil g l*plateauLength (flipOuter (residual g l))
abbrev outerL (g:Rule) (l:I) := dil g l*topLength (residual g l)
abbrev outerR (g:Rule) (l:I) := dil g l*topLength (flipOuter (residual g l))
abbrev Projected (f g h:Rule) (l:I) :=
  Project (z g) (leftWidth g l-z g) (rightWidth g l) (costA g l) (costB g l)
    (pLeft g l) (pRight g l) (projL g l) (projR g l) (outerL g l) (outerR g l)
    (parent f g h l).slack

include a b c
theorem project_from (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l)
    (hn:volume (Action.hiC (residual g l))≠0)
    (hj:Stem (residual g l) r) (hk:Stem (flipOuter (residual g l)) r)
    (h₁:EdgeTest (residual g l) r (pLeft g l/dil g l))
    (h₂:EdgeTest (flipOuter (residual g l)) r (pRight g l/dil g l)) :
    Projected f g h l := by
  have ht := transport_at a b c hp hr
  have he := parameters a b c
  have hd : 0<dil g l := div_pos (sub_pos.mpr (child_gap a c.blocks).1) (upos a.term.sel)
  obtain ⟨hl,hu,hz⟩ := shifted a b c hr
  obtain ⟨hA,hB⟩ := rise_lengths a b c hp hr
  obtain ⟨hv,hw⟩ := top_excess a b c hp hr
  rw [length_a f h l (upos a.term.sel)] at hv
  have hw₁ := upper_start ht.meas ht.alt ht.response hp ht.pin
  have hw₂ := upper_start (flipOuter_meas ht.meas) (flipOuter_alt ht.alt)
    ht.response.flip hp ht.pin'
  have hL := scaled_edge ht.alt hn hw₁ hd hz hl hu hA hB h₁
  have hR := scaled_edge (flipOuter_alt ht.alt) (flip_plateau_pos hn) hw₂ hd hz
    hu hl hB hA h₂
  rw [excess_flip ht.alt] at hR
  unfold Projected
  rw [←hv]
  refine ⟨hw.trans_eq hv.symm,hL,hR,?_⟩
  have hra : r<lowerCut (residual g l) :=
    show (r:ℝ)<q (residual g l) from sub_pos.mp (pos_of_mul_pos_right (hu.trans_gt he.jp) hd.le : 0 < q (residual g l)-r)
  have hrb : r<lowerCut (flipOuter (residual g l)) :=
    show (r:ℝ)<t (residual g l) from sub_pos.mp (pos_of_mul_pos_right
      (hl.trans_gt (by linarith only [he.fmin])) hd.le : 0 < t (residual g l)-r)
  exact shell_scaled ht.meas ht.alt hra hrb (stem_flat ht.alt hj)
    (stem_flat (flipOuter_alt ht.alt) hk) hn (shell_trial a b c hp hr)
    hd hz hl hu hA hB rfl rfl

theorem projection_choice (w:Projected f g h l) :
    (leftWidth g l-z g<projL g l ∧ projR g l≤rightWidth g l) ∨
    (rightWidth g l<projR g l ∧ projL g l≤leftWidth g l-z g) :=
  project_choice (parameters a b c) w

#print axioms project_from
#print axioms projection_choice
end Colouring.Continuum.Residual.Arms.Swap
