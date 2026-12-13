import TreeChildBackBill

/-! W03. The two middle positions pay the two independent trace
lengths. Off the residual the degree table is deterministic. -/
open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large Hessian
open Collapse (Bounded)
variable {g h : Rule} {l w : I} {p : Blocks} {r m : ℝ} {ρ : I → I}
  {F : I → ℝ} (a : Board g h l w p r ρ) (b : Shift g l w r F m)

include a
lemma middle_low :
    ∀ᵐ v:Pair,v.1∈H g l r → v.2∈H g l r →
      1-N h v.1 v.2=q g+kLength g l v.1 ∧ D h v.1 v.2=1-q g-P₀ g l (ρ v.2) := by
  filter_upwards [ae_before a.shell,ae_after a.shell,ae_before a.inner,ae_after a.inner]
    with v hh hv hi hj hx hy
  have hn : Bounded (fun z => W h z v.1 v.2) :=
    (Collapse.bbits a.meas).comp (measurable_id.prodMk measurable_const)
  have hd : Bounded (fun z => W h v.1 v.2 z) :=
    (Collapse.bbits a.meas).comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))
  have expan {f f' : I → ℝ} (hf : Bounded f)
      (h0 : ∀ᵐ z:I, z<lowerCut g → f z=0)
      (h1 : ∀ᵐ z:I, σ l < z → f z=1)
      (hz : ∀ᵐ z:I, z∈J g l → 1-f z=f' z) :
      (∫ z, f z) = 1-q g-(∫ z in J g l,f' z) := by
    rw [← setIntegral_congr_ae (show MeasurableSet (J g l) from measurableSet_Ioo) hz,
      Mark.round_integral hf.int a.order.le h0 h1,
      integral_sub (integrable_const _) hf.int.integrableOn,
      setIntegral_const,smul_eq_mul,massIoo a.order.le]
    change 1-(σ l:ℝ)+(∫ z in J g l,f z)=1-(lowerCut g:ℝ)-_
    unfold J
    ring
  constructor
  · have he := expan (f':=fun z => outgoingTrace g l (z,v.1)) hn
      (hh.mono fun _ h h' => W_false (h.stop h' hx.1.1))
      (hh.mono fun _ h h' => W_true (h.early h' hx.1 (a.sel.orient.trans_lt hy.1.1)))
      (hi.mono fun _ h h' => h.right h' hx hy)
    rw [show N h v.1 v.2=∫ z,W h z v.1 v.2 from (Collapse.int_in a.meas v).symm,he]
    unfold kLength col J
    simp only [q]
    ring
  rw [show D h v.1 v.2=∫ z,W h v.1 v.2 z from (Collapse.int_out a.meas v).symm]
  refine expan (f':=fun z => incomingTrace g l (ρ v.2,z)) hd ?_
    (hv.mono fun _ h h' => W_true (h.late hx.1.1 hy.1 h'))
    (hj.mono fun _ h h' => h.left hx hy h')
  filter_upwards [hv,hj,volume.ae_ne (small g)] with z hv hj ht hz
  rcases lt_or_gt_of_ne ht with h|h
  · exact W_false (hv.last (a.sel.orient.trans_lt hy.1.1) h)
  exact W_false (hj.band hx.1 hy ⟨h,hz⟩)

lemma middle_strip :
    ∀ᵐ v:Pair, v.1∈J g l ∪ E₁ l w → v.2∈E₁ l w →
      D h v.1 v.2=(l:ℝ) := by
  filter_upwards [ae_after a.shell,measurePreserving_snd.quasiMeasurePreserving.ae a.geometry]
    with v hv hg hx hy
  have hh : v.1∈Ioo (lowerCut g) w :=
    hx.elim (fun h => ⟨h.1,h.2.trans a.last⟩) (fun h => ⟨a.order.trans h.1,h.2⟩)
  rw [show (l:ℝ)=1-(σ l:ℝ) by simp,← ResetData.length]
  apply measureReal_congr
  filter_upwards [hv,zone g l] with z hz ht
  apply propext
  rcases ht with h|h|h|h
  · exact iff_of_false (hz.last (a.sel.orient.trans_lt (a.order.trans hy.1)) h)
      (h.trans_le (a.sel.orient.trans a.order.le)).not_gt
  · exact iff_of_false (hz.wing hh hy.1 h) (h.2.trans a.order).not_gt
  · refine iff_of_false ((hz.P hh.1 hy.1 h.1).mpr ?_) h.2.not_gt
    rw [(hg.base hy).1,(hg.base hy).2]
    exact ⟨hh.2,h.2⟩
  refine iff_of_true ?_ h
  by_contra hn
  have he := ((hz.P hh.1 hy.1 (a.order.trans h)).mp hn).2
  rw [(hg.base hy).1] at he
  exact he.not_gt h

lemma middle_cross :
    ∀ᵐ v:Pair,v.1∈E₁ l w → v.2∈J g l →
      1-N h v.1 v.2=(w:ℝ) ∧ D h v.1 v.2=1-t g := by
  filter_upwards [ae_before a.shell,ae_after a.shell,
    measurePreserving_fst.quasiMeasurePreserving.ae a.geometry] with v hv hi hg hx hy
  constructor
  · suffices N h v.1 v.2=1-(w:ℝ) by rw [this,sub_sub_cancel]
    rw [← ResetData.length]
    apply measureReal_congr
    filter_upwards [hv,volume.ae_ne (lowerCut g),volume.ae_ne w] with z hz hq hw
    apply propext
    rcases lt_or_gt_of_ne hq with h|h
    · exact iff_of_false (hz.stop h (a.order.trans hx.1))
        (h.trans (a.order.trans a.last)).not_gt
    have he := hz.P h hx.1 hy.1
    rw [(hg.base hx).1,(hg.base hx).2,and_iff_left hy.2] at he
    rcases lt_or_gt_of_ne hw with h'|h'
    · exact iff_of_false (he.mpr h') h'.not_gt
    exact iff_of_true (of_not_not (mt he.mp h'.not_gt)) h'
  rw [show t g=(small g:ℝ) from rfl,← ResetData.length]
  apply measureReal_congr
  filter_upwards [hi,volume.ae_ne (small g)] with z hz ht
  apply propext
  rcases lt_or_gt_of_ne ht with h|h
  · exact iff_of_false (hz.last (a.sel.orient.trans_lt hy.1) h) h.not_gt
  exact iff_of_true (hz.early hx.1 hy h) h

#print axioms middle_low
#print axioms middle_strip
#print axioms middle_cross
end Colouring.Continuum.Residual.Arms
