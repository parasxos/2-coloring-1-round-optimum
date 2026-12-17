module

public import StrictEulerSum

@[expose] public section


/-! R10. Exact contributions from upper strips and low ranks to marked pairs. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Mark
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)


open Hessian (W W_false W_true)
open ResetData (inc outSet length)
lemma round_integral {F:I→ℝ} {a b:I} (hi:Integrable F volume) (ha:a≤b)
    (he : ∀ᵐ z:I, z<a → F z=0) (hh : ∀ᵐ z:I, b<z → F z=1) :
    (∫ z, F z) = 1-(b:ℝ)+(∫ z in Ioo a b,F z) := by
  have he' : (∫ z, F z)=(∫ z in Ioo a 1,F z) := by
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [he,volume.ae_ne (1:I),volume.ae_ne a] with z hz ht hu
    rcases lt_or_gt_of_ne hu with h|h
    · rw [indicator_of_notMem (show z∉Ioo a 1 from fun e => h.not_gt e.1),hz h]
    rw [indicator_of_mem (show z∈Ioo a 1 from ⟨h,lt_of_le_of_ne z.2.2 ht⟩)]
  have he'' : (∫ z in Ioo b 1, F z) = ∫ _ in Ioo b (1:I),(1:ℝ) :=
    setIntegral_congr_ae measurableSet_Ioo (hh.mono fun _ hz h => hz h.1)
  rw [he',split_interval hi ha b.2.2,he'',setIntegral_const,smul_eq_mul,mul_one,massIoo b.2.2,
    add_comm]
  rfl

include a b c
lemma strip_pairs :
    (∀ᵐ v : Pair, σ l < v.1 → lowerCut g < v.2 → (if v.2 < p.lo v.1 then
      outX g h v=Large.gap g ∧ N h v.1 v.2=1-(p.hi v.1:ℝ) else outX g h v=0)) ∧
    (∀ᵐ v:Pair, v.1∈Strip.J g l → σ l < v.2 → outX g h v=0) ∧
    (∀ᵐ v:Pair, σ l < v.1 → v.2 ∈ Strip.band g → outX g h v=Large.gap g) ∧
    (∀ᵐ v:Pair, v.1∈Strip.J g l → v.2 ∈ Strip.band g →
      N h v.1 v.2=(l:ℝ)+(∫ x in Strip.J g l, W h x v.1 v.2)) ∧
    (∀ᵐ v:Pair, v.1∈Strip.band g → v.2 ∈ Strip.band g →
      N h v.1 v.2-inX g h v=(l:ℝ)+(∫ x in Strip.J g l, W h x v.1 v.2)) := by
  have hj := (child_gap a c.blocks).1
  have ha := ae_before (Residual.Pins.outer a b c)
  have hc := ae_after (Residual.Pins.outer a b c)
  have hi (v:Pair) : Integrable (fun z => W h z v.1 v.2) volume :=
    ((Collapse.bbits c.blocks.meas).comp (measurable_id.prodMk measurable_const)).int
  have hn (v:Pair) : N h v.1 v.2=∫ z, W h z v.1 v.2 := (Collapse.int_in c.blocks.meas v).symm
  refine ⟨?_,?_,?_,?_,?_⟩
  · filter_upwards [ae_after c.blocks.wing,ae_before c.blocks.cube,ha,
      measurePreserving_fst.quasiMeasurePreserving.ae c.blocks.blocks.interior] with v hv hv' h₀ he hx hy
    split
    next ht =>
      constructor
      · rw [outX,inside (a:=1) a.term.sel,mul_one]
        filter_upwards [hv] with z hz hz'
        exact W_true ((hz (hj.trans hx) hy hz'.1 hz'.2 (.inl hx)).mpr ⟨hx,ht⟩)
      change volume.real (inc h v.1 v.2) = 1-(p.hi v.1:ℝ)
      rw [← length]
      apply measureReal_congr
      filter_upwards [hv',h₀,volume.ae_ne (lowerCut g),volume.ae_ne (p.hi v.1)] with z hz h' hq hp
      rcases lt_or_gt_of_ne hq with h₁|h₁
      · exact iff_of_false (h'.stop h₁ (hj.trans hx)) (h₁.trans ((hj.trans hx).trans (he hx).2.2.1)).not_gt
      have hh := hz h₁ (hj.trans hx) hy (.inr (.inl hx))
      rcases lt_or_gt_of_ne hp with h₂|h₂
      · exact iff_of_false (hh.mpr ⟨hx,h₂,ht⟩) h₂.not_gt
      exact iff_of_true (by_contra fun h => h₂.not_gt (hh.mp h).2.1) h₂
    next ht =>
      rw [outX,inside (a:=0) a.term.sel,mul_zero]
      filter_upwards [hv] with z hz hz'
      exact W_false fun h => ht ((hz (hj.trans hx) hy hz'.1 hz'.2 (.inl hx)).mp h).2
  · filter_upwards [ae_after c.blocks.wing] with v hv hx hy
    rw [outX,inside (a:=0) a.term.sel,mul_zero]
    filter_upwards [hv] with z hz hz'
    exact W_false fun h => hx.2.not_gt ((hz hx.1 (hj.trans hy) hz'.1 hz'.2 (.inr hy)).mp h).1
  · filter_upwards [hc] with v hv hx hy
    rw [outX,inside (a:=1) a.term.sel,mul_one]
    filter_upwards [hv] with z hz hz'
    exact W_true (hz.upper hx hy hz'.1)
  · filter_upwards [ha,ae_before c.blocks.wing,
      ae_before (measurePreserving_fst.quasiMeasurePreserving.ae c.blocks.blocks.interior)] with v hv hw he hx hy
    rw [hn,round_integral (hi v) hj.le (hv.mono fun _ hz h => W_false (hz.stop h hx.1)),
      unitInterval.coe_symm_eq,sub_sub_cancel]
    filter_upwards [hw,he] with z hz hz' h
    exact W_true ((hz (hj.trans h) hx.1 hy.1 hy.2 (.inl h)).mpr ⟨h,hx.2.trans_le (hz' h).1⟩)
  filter_upwards [ha] with v hv hx hy
  rw [hn,round_integral (hi v) (a.term.sel.orient.trans hj.le)
    (hv.mono fun _ hz h => W_false fun e => hy.2.not_gt ((hz.low h hx.2).mp e))
    (hv.mono fun _ hz h => W_true (hz.upper h hx hy.1)),
    split_interval (hi v) a.term.sel.orient hj.le,unitInterval.coe_symm_eq,sub_sub_cancel]
  unfold inX Strip.band Strip.J
  ring

#print axioms strip_pairs


end Colouring.Continuum.Residual.Mark
