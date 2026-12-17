module

public import TreeEulerShift

@[expose] public section


/-! R10. A common integral for all overlaps of the three middle-rank
windows retains precisely the same intermediate mark in both factors. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Mark
open ZPlateau Hessian Strip Large
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

def prev (h : Rule) (A : Set I) (v : Pair) := ∫ x in A, W h x v.1 v.2
def nextW (h : Rule) (C : Set I) (v : Pair) := ∫ z in C, W h v.1 v.2 z

lemma boxes (hh : Measurable h) {A B C : Set I} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hC : MeasurableSet C) :
    (∫ v in B ×ˢ C, prev h A v) = ∫ v in A ×ˢ B, nextW h C v := by
  let F := (A ×ˢ B ×ˢ C).indicator (bits h)
  have hi : Integrable F volume := (Collapse.bbits hh).int.indicator (hA.prod (hB.prod hC))
  have he : (∫ v in B ×ˢ C, prev h A v) = ∫ v, F v := by
    have hu := PairStep.inward_mp
    have hm := hu.integrable_comp_of_integrable hi
    erw [← hu.integral_comp',Measure.volume_eq_prod (α:=PairStep.P) (β:=I),integral_prod _ hm,
      ← integral_indicator (hB.prod hC)]
    apply integral_congr_ae
    filter_upwards with p
    by_cases hp : p∈B ×ˢ C
    · rw [indicator_of_mem hp,prev,← integral_indicator hA]
      apply integral_congr_ae
      filter_upwards with x
      change A.indicator _ x = F (x,p)
      unfold F
      by_cases hx : x∈A
      · rw [indicator_of_mem hx,indicator_of_mem (show (x,p)∈A ×ˢ B ×ˢ C from ⟨hx,hp⟩)]
        rfl
      rw [indicator_of_notMem hx,indicator_of_notMem
        (show (x,p)∉A ×ˢ B ×ˢ C from fun h => hx h.1)]
    rw [indicator_of_notMem hp]
    exact (integral_eq_zero_of_ae (Eventually.of_forall fun x => indicator_of_notMem
      (show (x,p) ∉ A ×ˢ B ×ˢ C from fun he => hp he.2) (bits h))).symm
  have hu := PairStep.outward_mp
  have hm := hu.integrable_comp_of_integrable hi
  erw [he,← hu.integral_comp',Measure.volume_eq_prod,integral_prod _ hm,
    ← integral_indicator (hA.prod hB)]
  apply integral_congr_ae
  filter_upwards with p
  by_cases hp : p∈A ×ˢ B
  · rw [indicator_of_mem hp,nextW,← integral_indicator hC]
    apply integral_congr_ae
    filter_upwards with x
    change F (p.1,p.2,x) = C.indicator _ x
    unfold F
    by_cases hx : x∈C
    · rw [indicator_of_mem hx,indicator_of_mem (show (p.1,p.2,x)∈A ×ˢ B ×ˢ C
        from ⟨hp.1,hp.2,hx⟩)]
      rfl
    rw [indicator_of_notMem hx,indicator_of_notMem
      (show (p.1,p.2,x)∉A ×ˢ B ×ˢ C from fun h => hx h.2.2)]
  rw [indicator_of_notMem hp]
  exact integral_eq_zero_of_ae (Eventually.of_forall fun x => indicator_of_notMem
    (show (p.1,p.2,x) ∉ A ×ˢ B ×ˢ C from fun he => hp ⟨he.1,he.2.1⟩) (bits h))

abbrev incoming (g h : Rule) (l : I) := prev h (Strip.J g l)
lemma incoming_bd (g : Rule) (l : I) (hh : Measurable h) : Bounded (incoming g h l) :=
  Large.slot_bd ((Collapse.bbits hh).comp measurable_swap) _ _

include a b c
lemma interior :
    ∀ᵐ v : Pair, v.1∈Strip.J g l → v.2∈Strip.J g l →
      N h v.1 v.2=(l:ℝ)+incoming g h l v := by
  have ha := ae_before (Residual.Pins.outer a b c)
  have hc := ae_before c.blocks.cube
  have hj := (child_gap a c.blocks).1
  filter_upwards [ha,hc] with v hv hw hx hy
  erw [← N_integral c.blocks.meas,round_integral ((Collapse.bbits c.blocks.meas).comp
    (measurable_id.prodMk measurable_const)).int hj.le
    (hv.mono fun _ hz h => W_zero (hz.stop h hx.1)) ?_,
    unitInterval.coe_symm_eq,sub_sub_cancel]
  · rfl
  filter_upwards [hw] with z hz h
  exact W_one (by_contra fun he => hx.2.not_gt
    ((hz (hj.trans h) hx.1 hy.1 (.inl h)).mp he).1)

#print axioms boxes
#print axioms interior
end Colouring.Continuum.Residual.Mark
