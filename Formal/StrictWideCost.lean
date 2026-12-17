module

public import StrictWidePin

@[expose] public section


/-! W04. Backwards support and forward prices directly in the original ranks. -/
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
lemma antitone_missing (hg:Measurable g) (ha:Alternating g) (l y:I) :
    Monotone (fun x:I => inMiss g l x y) := by
  intro x z hx
  refine setIntegral_mono_on ((Bounded.one.sub ((Collapse.bbits hg).comp
    (measurable_id.prodMk measurable_const))).int.integrableOn)
    ((Bounded.one.sub ((Collapse.bbits hg).comp
      (measurable_id.prodMk measurable_const))).int.integrableOn) measurableSet_Ioo ?_
  intro w _
  apply sub_le_sub_left
  change Hessian.W g w z y ≤ Hessian.W g w x y
  by_cases hw : g (w,z,y)=true
  · rw [Hessian.W_true hw,Hessian.W_true (Bool.le_iff_imp.mp (ha le_rfl hx le_rfl) hw)]
  exact (Hessian.W_false hw).trans_le (bits_bounds g _).1

include a b c
theorem wide_backward : Backward g h l (height g l+Large.gap g) := by
  have hd : ∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l → N h v.1 v.2 ≤ 1-q g := by
    filter_upwards [pair_data a b c] with v hv hx hy
    rw [(hv hx hy).inc_eq]
    exact sub_le_self _ (integral_nonneg (fun z => sub_nonneg.mpr (bits_bounds g (z,v.1,v.2)).2))
  filter_upwards [residual_out a c,at_first (ae_before (weak_bit c.blocks.meas c.blocks.opt)),
    at_first (ae_before (at_first hd))] with v hv hw hd hx hy hz hn
  filter_upwards [hw,hd] with z hw hd h'
  by_contra ht
  have hb : (σ l:ℝ)-(height g l+Large.gap g) < v.2.2 := hz.2
  rw [Mark.height_gap,unitInterval.coe_symm_eq] at hb
  linarith only [hb,hv hx hy hz.1 hn,hw.2 ht,hd h' hx]

lemma high_out_cap :
    ∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l ∪ Strip.band g → q g<N h v.1 v.2 →
      D h v.1 v.2 ≤ 1-q g := by
  filter_upwards [ae_after (weak_bit c.blocks.meas c.blocks.opt),ae_after (Pins.outer a b c),
    measurePreserving_snd.quasiMeasurePreserving.ae (ae_fwd (Mark.pins a b c).through)]
    with v hv ho hh _ hy hn
  have he : small g<v.2 := hy.elim (fun h => a.term.sel.orient.trans_lt h.1) And.left
  rw [q,← length]
  apply len_ae
  filter_upwards [hv,ho,hh,volume.ae_ne (small g),volume.ae_ne (lowerCut g)] with z hz hz' hd hs hq h'
  rcases lt_or_gt_of_ne hq with h₀|h₀
  · rcases lt_or_gt_of_ne hs with h₁|h₁
    · exact (hz'.last he h₁ h').elim
    have hu := hz.1 h'
    rw [hd he ⟨h₁,h₀⟩] at hu
    linarith only [hn,hu,(Mark.outX_bounds g c.blocks.meas a.term.sel (v.2,z)).1]
  exact h₀

lemma high_arm :
    ∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l ∪ Strip.band g →
      (∀ᵐ x:I,x∈leftSet g l → h (x,v)=true) → q g<N h v.1 v.2 := by
  filter_upwards [Mark.interior a b c,(Mark.strip_pairs a b c).2.2.2.1] with v hv hw hx hy hh
  have he : β g l ≤ Mark.incoming g h l v := by
    have hm : (∫ _ in leftSet g l,(1:ℝ)) ≤ ∫ x in leftSet g l,Hessian.W h x v.1 v.2 :=
      setIntegral_mono_on_ae (integrable_const _) ((Collapse.bbits c.blocks.meas).comp
        (measurable_id.prodMk measurable_const)).int.integrableOn (H_meas ..)
        (hh.mono fun _ hx h' => (Hessian.W_true (hx h')).ge)
    rw [setIntegral_const,smul_eq_mul,mul_one,H_mass (β_pos a c).le (β_cap _ _)] at hm
    exact hm.trans (setIntegral_mono_set ((Collapse.bbits c.blocks.meas).comp
      (measurable_id.prodMk measurable_const)).int.integrableOn
      (Eventually.of_forall fun _ => (bits_bounds _ _).1) (Eventually.of_forall fun _ h => h.1))
  have hm : N h v.1 v.2=(l:ℝ)+Mark.incoming g h l v := hy.elim (hv hx) (hw hx)
  linarith only [he,hm,c.right,Mark.height_gap g l]

#print axioms wide_backward
#print axioms high_arm


end Colouring.Continuum.Residual.Arms
