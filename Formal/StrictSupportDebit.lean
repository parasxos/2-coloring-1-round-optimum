module

public import StrictSupportDemand

@[expose] public section


/-! W02. Outgoing incidence at residual pairs off the left arm includes the band payment. -/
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
include a b c
theorem out_charge (d:Border g l) {R:ℝ} (hb:Forward g h l R) :
    ∀ᵐ v:Pair,v.1∈H g l R → v.2∈J g l \ leftSet g l →
      1-q g-(α g l+B₀ g l/i₀ g l-Large.gap g+(Large.gap g)^2/i₀ g l) ≤ D h v.1 v.2 := by
  apply price_pair (H_meas _ _ _) (measurableSet_Ioo.diff (H_meas _ _ _))
    (Hessian.D_bd c.blocks.meas).meas
  have he := edges_cash a b c d
  filter_upwards [ae_fwd (ae_after hb),ae_fwd (pair_data a b c)] with r hr hp hx
  filter_upwards [hr,hp,ae_fwd he,exchange_out a b c d r,ae_fwd (Mark.pins a b c).through]
    with y h₀ hh hw hj ht hy
  have h₁ := hh hx.1 hy.1
  have hi : (∫ _ in J g l \ outSet h r y,i₀ g l) ≤
      ∫ z in J g l \ outSet h r y,D h y z-(1-((l:ℝ)+α g l)) := by
    refine setIntegral_mono_on_ae (integrable_const _) ((d_int c.blocks.meas y).sub
      (integrable_const _)).integrableOn (measurableSet_Ioo.diff (out_meas c.blocks.meas _ _)) ?_
    filter_upwards [h₀,hw] with z hz hz' h'
    have hu : 1-t g≤D h y z := by
      change 1-(small g:ℝ)≤D h y z
      rw [← length]
      apply len_ae
      filter_upwards [hz hx hy.1 h'.1 h'.2,(hz' hy.1 h'.1).2.2.2,volume.ae_ne (σ l),
        volume.ae_ne (lowerCut g)] with w h₁ h₂ hn hq h'
      rcases lt_or_gt_of_ne hq with h|h
      · exact h₁ (.inr ⟨h',h⟩)
      exact (lt_or_gt_of_ne hn).elim (fun ha => h₁ (.inl ⟨h,ha⟩)) (fun ha=>h₂ ha)
    unfold i₀ height
    rw [show (edge g:ℝ)=1-t g from rfl,unitInterval.coe_symm_eq]
    linarith only [hu]
  have hi' : (∫ _ in Strip.band g,i₀ g l-Large.gap g) ≤
      ∫ z in Strip.band g,D h y z-(1-((l:ℝ)+α g l)) := by
    refine setIntegral_mono_on_ae (integrable_const _) ((d_int c.blocks.meas y).sub
      (integrable_const _)).integrableOn measurableSet_Ioo ?_
    filter_upwards [ht] with z hz h'
    rw [hz (a.term.sel.orient.trans_lt hy.1.1) h']
    unfold i₀ height Large.gap
    rw [show (edge g:ℝ)=1-t g from rfl,unitInterval.coe_symm_eq]
    linarith only [(Mark.outX_bounds g c.blocks.meas a.term.sel (y,z)).1]
  rw [setIntegral_const,smul_eq_mul,sdiff_J (child_gap a c.blocks).1.le
    (out_meas c.blocks.meas _ _) h₁.out_mass] at hi
  rw [setIntegral_const,smul_eq_mul,band_mass a.term.sel] at hi'
  have hd : Disjoint (Strip.band g) (J g l \ outSet h r y) := disjoint_left.mpr
    (fun _ hz h => hz.2.not_gt h.1.1)
  have he' := hj hy
  have hin : IntegrableOn (fun z=>D h y z-(1-((l:ℝ)+α g l))) (Strip.band g) volume := ((d_int c.blocks.meas y).sub (integrable_const (1-((l:ℝ)+α g l)))).integrableOn
    (s:=Strip.band g)
  rw [setIntegral_union hd (measurableSet_Ioo.diff (out_meas c.blocks.meas _ _))
    hin ((d_int c.blocks.meas y).sub (integrable_const _)).integrableOn] at he'
  have hu : outMiss g l r y-α g l+Large.gap g ≤ (B₀ g l+(Large.gap g)^2)/i₀ g l :=
    (le_div_iff₀ (i_pos c)).mpr (by linarith only [hi,hi',he'])
  rw [add_div] at hu
  linarith only [hu,h₁.out_lower]

#print axioms out_charge


end Colouring.Continuum.Residual.Arms
