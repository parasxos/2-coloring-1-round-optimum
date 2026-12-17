module

public import StrictHingeActions

@[expose] public section


/-! W05. The true degree at the residual price is either saturated or no larger than the threshold after complementation. -/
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

open ResetData Mark
variable (d:Regime g h l)
lemma common_mass {S:Set I} (hg:lowerCut g≤σ l) (hs:MeasurableSet S) (hx:Ioi (σ l) ≤ᵐ[volume] S)
    (hy:S ≤ᵐ[volume] Ioi (small g)) :
    volume.real S-volume.real (Strip.band g∩S)=(l:ℝ)+volume.real (S∩J g l) := by
  have he : S=ᵐ[volume] (Strip.band g∩S) ∪ ((S∩J g l)∪Ioi (σ l)) := by
    filter_upwards [zone g l,hx,hy] with z hz h₁ h₂
    refine ⟨fun h => ?_,fun h => h.elim And.right (fun h => h.elim And.left h₁)⟩
    rcases hz with hp|hp|hp|hp
    · exact (hp.not_gt (h₂ h)).elim
    · exact .inl ⟨hp,h⟩
    · exact .inr (.inl ⟨h,hp⟩)
    exact .inr (.inr hp)
  have h₀ : Disjoint (Strip.band g∩S) ((S∩J g l)∪Ioi (σ l)) := disjoint_left.mpr
    (fun z hz h => h.elim (fun h => hz.1.2.not_gt h.2.1) (fun h => hz.1.2.not_gt (hg.trans_lt h)))
  have h₁ : Disjoint (S∩J g l) (Ioi (σ l)) :=
    disjoint_left.mpr (fun z hz h => hz.2.2.not_gt h)
  rw [measureReal_congr he,measureReal_union h₀ ((hs.inter measurableSet_Ioo).union measurableSet_Ioi),
    measureReal_union h₁ measurableSet_Ioi,length,unitInterval.coe_symm_eq,sub_sub_cancel]
  ring

lemma step_pair {S:Set I} {P:Prop} {W:ℝ}
    (hc:0≤cRank g l) (hc':cRank g l ≤ Strip.L g l)
    (hs:MeasurableSet S) (he:W=(l:ℝ)+volume.real (S∩J g l))
    (hf:∀ᵐ z:I,z∈J g l→P→z∉S)
    (hw:∀ᵐ z:I,z∈initial g l→¬P→z∈S) :
    (W=l ∧ P) ∨ (q g≤W ∧ ¬P) := by
  rw [he]
  by_cases hh:P
  · have hm : volume (S∩J g l)=0 := by
      have hv : ∀ᵐ z:I,z∉S∩J g l := hf.mono fun _ hz h => hz h.2 hh h.1
      simpa only [ae_iff,not_not,Set.setOf_mem_eq] using hv
    exact .inl ⟨by rw [measureReal_def,hm,ENNReal.toReal_zero,add_zero],hh⟩
  have hl := len_ae (show initial g l≤ᵐ[volume] S∩J g l from
    hw.mono fun _ hz h => ⟨hz h hh,h.1⟩)
  rw [initial,H_mass hc hc',cRank,Mark.height_gap] at hl
  exact .inr ⟨by linarith only [hl],hh⟩

include a b c d
theorem hinge_in : ∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l →
    (N h v.1 v.2=l ∧ inDeg g v≤l) ∨ (q g≤N h v.1 v.2 ∧ ¬inDeg g v≤l) := by
  filter_upwards [ae_before c.blocks.residual,ae_before (incoming_action a b c d),
    pair_data a b c] with v hv hw hh hx hy
  refine step_pair d.phase.pos.le d.phase.size (inc_meas c.blocks.meas v.1 v.2) ?_ ?_ ?_
  · rw [(hh hx hy).inc_mass,(hh hx hy).inc_eq,Strip.L,unitInterval.coe_symm_eq]
    ring
  · filter_upwards [hv] with z hz h' h'' ht
    exact cut_high (flipOuter_alt a.flat.alt) (x:=v.2) (y:=v.1) h'' h'.2
      ((hz h'.2 hx.2 hy.2).symm.trans ht)
  filter_upwards [hw] with z hz h' h''
  exact by_contra fun e => h'' ((hz h' hx hy).mp e)

theorem hinge_out : ∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l →
    (D h v.1 v.2-outX g h v=l ∧ outDeg g v≤l) ∨
    (q g≤D h v.1 v.2-outX g h v ∧ ¬outDeg g v≤l) := by
  filter_upwards [ae_after c.blocks.residual,ae_after (outgoing_action a b c d),
    pair_data a b c,edges_cash a b c d.phase.toBorder] with v hv hw hh he hx hy
  refine step_pair d.phase.pos.le d.phase.size (out_meas c.blocks.meas v.1 v.2) ?_ ?_ ?_
  · have hu : outX g h v=volume.real (Strip.band g∩outSet h v.1 v.2) := by
      change (∫ x in Strip.band g,(outSet h v.1 v.2).indicator (1:I→ℝ) x)=_
      rw [integral_indicator_one (out_meas c.blocks.meas ..),measureReal_def,measureReal_def,
        Measure.restrict_apply (out_meas c.blocks.meas ..),inter_comm]
    rw [hu]
    exact common_mass (child_gap a c.blocks).1.le (out_meas c.blocks.meas _ _)
      (he hx hy).2.2.2 (hh hx hy).out_small
  · filter_upwards [hv] with z hz h' h'' ht
    exact cut_high a.flat.alt h'' h'.2 ((hz hx.2 hy.2 h'.2).symm.trans ht)
  filter_upwards [hw] with z hz h' h''
  exact by_contra fun e => h'' ((hz hx hy h').mp e)

#print axioms hinge_in
#print axioms hinge_out


end Colouring.Continuum.Residual.Arms
