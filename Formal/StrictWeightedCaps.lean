module

public import StrictWeightedTrial

@[expose] public section


/-! W08. Cap both sets of vanishing sections including the band loss. -/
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
abbrev beforeCap (g:Rule) (l:I) := β g l+A₀ g l/j₀ g l
abbrev afterCap (g:Rule) (l:I) :=
  α g l+(B₀ g l+Large.gap g*cRank g l)/(α g l-cRank g l)

include a b c
theorem cap_post :
    ∀ᵐ y:I, y∈J g l \ leftSet g l → volume.real (post g l y)≤afterCap g l := by
  have d := border a b c
  filter_upwards [trial_post a b c d,ae_fwd (pair_data a b c),ae_fwd (Mark.pins a b c).through]
    with y he hp hh hy
  have hi : (∫ _ in Strip.band g ∪ post g l y,α g l-cRank g l) ≤
      ∫ z in Strip.band g ∪ post g l y,D h y z-(1-((l:ℝ)+α g l)) := by
    refine setIntegral_mono_on_ae (integrable_const _) ((d_int c.blocks.meas y).sub
      (integrable_const _)).integrableOn (measurableSet_Ioo.union (post_meas a.flat.meas l y)) ?_
    filter_upwards [hp,hh] with z hz ht h'
    have hw : 1-q g ≤ D h y z := by
      rcases h' with hu|hu
      · rw [ht (a.term.sel.orient.trans_lt hy.1.1) hu]
        exact le_add_of_nonneg_right (Mark.outX_bounds g c.blocks.meas a.term.sel (y,z)).1
      simpa only [hu.2,sub_zero] using (hz hy.1 hu.1).out_lower
    rw [cRank,Mark.height_gap]
    linarith only [hw]
  have hd : Disjoint (Strip.band g) (post g l y) := disjoint_left.mpr
    (fun _ hz h => hz.2.not_gt h.1.1)
  rw [setIntegral_const,smul_eq_mul,measureReal_union hd (post_meas a.flat.meas l y),
    band_mass a.term.sel] at hi
  rw [afterCap,←sub_le_iff_le_add',le_div_iff₀ (sub_pos.mpr d.alpha)]
  have hw := he hy
  unfold i₀ at hw
  unfold cRank at *
  linarith only [hw,hi]

theorem cap_pre :
    ∀ᵐ x:I,x∈J g l \ rightSet g l → volume.real (pre g l x)≤beforeCap g l := by
  filter_upwards [trial_pre a b c (border a b c),ae_rev (pair_data a b c)] with x he hp hx
  have hi : (∫ _ in pre g l x,j₀ g l) ≤
      ∫ z in pre g l x,N h z x-(1-((l:ℝ)+β g l)) := by
    refine setIntegral_mono_on_ae (integrable_const _) ((n_int c.blocks.meas x).sub
      (integrable_const _)).integrableOn (pre_meas a.flat.meas l x) ?_
    filter_upwards [hp] with z hz h'
    have hw : N h z x=1-q g := by simpa only [h'.2,sub_zero] using (hz h'.1 hx.1).inc_eq
    unfold j₀
    linarith only [hw,Mark.height_gap g l]
  rw [setIntegral_const,smul_eq_mul] at hi
  rw [beforeCap,← sub_le_iff_le_add',le_div_iff₀ (j_pos c)]
  linarith only [he hx,hi]

#print axioms cap_post
#print axioms cap_pre


end Colouring.Continuum.Residual.Arms
