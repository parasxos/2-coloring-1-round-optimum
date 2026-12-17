module

public import StrictSupportMargin

@[expose] public section


/-! W04. Full exterior trial on the unmodified parent with its actual band actions. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)

open ResetData
abbrev gapSet (g h: Rule) (_l x y:I) := Ioi (small g) \ outSet h x y
abbrev liftCost (h:Rule) (x y:I) (z:I) := D h y z - (1-N h x y)
abbrev residualN (h:Rule) (l x y:I) := N h x y-(l:ℝ)
lemma lift_int (hh:Measurable h) (x y:I) : Integrable (liftCost h x y) volume :=
  (d_int hh y).sub (integrable_const _)

include a b c
theorem lift_trial : ∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l →
    residualN h l v.1 v.2*(nA g l v.1-height g l) ≤
      ∫ z in gapSet g h l v.1 v.2,liftCost h v.1 v.2 z := by
  have hk := c.blocks.meas
  have hm := ResetData.response hk c.blocks.opt
    (fun p => inc h p.1 p.2 \ (inc h p.1 p.2 ∩ J g l))
    (fun p => outSet h p.1 p.2 ∪ gapSet g h l p.1 p.2)
    (by
      have hh := (event_meas hk).preimage (show Measurable (fun z:Pair×I => (z.2,z.1)) from
        measurable_snd.prodMk measurable_fst)
      exact hh.diff (hh.inter (measurableSet_Ioo.preimage measurable_snd)))
    (by
      have hh := (event_meas hk).preimage (show Measurable (fun z:Pair×I => (z.1.1,z.1.2,z.2)) from
        measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
      exact hh.union ((measurableSet_Ioi.preimage measurable_snd).diff hh))
  filter_upwards [hm,pair_data a b c,ae_after (weak_bit hk c.blocks.opt),
    measurePreserving_fst.quasiMeasurePreserving.ae (ae_rev (costs a b c))] with v hv hh hw he hx hy
  rw [← pay_orig hk] at hv
  have ho : worth (D h v.2) (fun z=>N h z v.1) (outSet h v.1 v.2 ∪ gapSet g h l v.1 v.2)
      (inc h v.1 v.2 \ (inc h v.1 v.2 ∩ J g l)) ≤
      worth (D h v.2) (fun z=>N h z v.1) (outSet h v.1 v.2) (inc h v.1 v.2) := by
    unfold pay at hv
    unfold worth
    linarith only [hv]
  have hu : 1-t g ≤ volume.real (outSet h v.1 v.2 ∪ gapSet g h l v.1 v.2) := by
    rw [show t g=(small g:ℝ) from rfl,← length]
    refine measureReal_mono ?_
    intro z hz
    by_cases h':z∈outSet h v.1 v.2
    · exact .inl h'
    exact .inr ⟨hz,h'⟩
  have he' : volume.real (inc h v.1 v.2) ≤ 1-(1-N h v.1 v.2) := by rw [sub_sub_cancel];exact le_rfl
  have hin := (inc_meas hk v.1 v.2).inter (show MeasurableSet (J g l) from measurableSet_Ioo)
  have hd := increase (out_meas hk _ _) (inc_meas hk _ _)
    (measurableSet_Ioi.diff (out_meas hk _ _)) hin (d_int hk _) (n_int hk _)
    (lift_int hk _ _) (Eventually.of_forall fun _ h => h.1) hu he'
    (by filter_upwards [hw] with z hz h'
        exact ⟨sub_nonneg.mpr (by linarith only [hz.2 h'.2]),le_rfl⟩) ho
  have hi : (∫ _ in inc h v.1 v.2 ∩ J g l,nA g l v.1-height g l) ≤
      ∫ z in inc h v.1 v.2 ∩ J g l,N h z v.1-(1-(1-t g)) := by
    refine setIntegral_mono_on_ae (integrable_const _) ((n_int hk _).sub
      (integrable_const _)).integrableOn hin ?_
    filter_upwards [he] with z hz h'
    change nA g l v.1-((1-(l:ℝ))-(1-t g)) ≤ _
    linarith only [(hz h'.2 hx).1]
  rw [setIntegral_const,smul_eq_mul,(hh hx hy).inc_mass] at hi
  rw [residualN,(hh hx hy).inc_eq,show 1-q g-inMiss g l v.1 v.2-(l:ℝ)=
    Strip.L g l-inMiss g l v.1 v.2 by unfold Strip.L;rw [unitInterval.coe_symm_eq];ring] <;> exact hi.trans hd

#print axioms lift_trial


end Colouring.Continuum.Residual.Arms
