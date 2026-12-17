module

public import StrictWeightedRaw
public import StrictWeightedSplit

@[expose] public section


/-! W08. Apply the ordered parent comparison on each set of vanishing sections. -/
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
def post (g:Rule) (l y:I) := {w | w∈J g l ∧ outMiss g l y w=0}
def pre (g:Rule) (l x:I) := {w | w∈J g l ∧ inMiss g l w x=0}
lemma post_meas (hf:Measurable g) (l y:I) : MeasurableSet (post g l y) :=
  measurableSet_Ioo.inter (measurableSet_eq_fun ((miss_after_bd hf g l).meas.comp
    (measurable_const.prodMk measurable_id)) measurable_const)
lemma pre_meas (hf:Measurable g) (l x:I) : MeasurableSet (pre g l x) :=
  measurableSet_Ioo.inter (measurableSet_eq_fun ((miss_prior_bd hf g l).meas.comp
    (measurable_id.prodMk measurable_const)) measurable_const)
include a b c
theorem trial_post (d:Border g l) :
    ∀ᵐ y:I, y∈J g l \ leftSet g l →
      (∫ z in Strip.band g ∪ post g l y, D h y z-(1-((l:ℝ)+α g l))) ≤
        α g l*i₀ g l+B₀ g l := by
  have hk := c.blocks.meas
  have hm := ResetData.response hk c.blocks.opt
    (fun p => inc h p.1 p.2 ∪ rightSet g l)
    (fun p => outSet h p.1 p.2 \ (Strip.band g ∪ post g l p.2))
    (((event_meas hk).preimage (measurable_snd.prodMk measurable_fst)).union
      ((H_meas _ _ _).preimage measurable_snd))
    (((event_meas hk).preimage (measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk measurable_snd))).diff
      ((measurableSet_Ioo.preimage measurable_snd).union
        ((measurableSet_Ioo.preimage measurable_snd).inter (measurableSet_eq_fun
          ((miss_after_bd a.flat.meas g l).meas.comp (measurable_fst.snd.prodMk measurable_snd)) measurable_const))))
  have he := edges_cash a b c d
  filter_upwards [low_N a b c (hm.and ((pair_data a b c).and
    (he.and (measurePreserving_fst.quasiMeasurePreserving.ae (ae_rev he)))))] with y hy hx
  obtain ⟨i,hi,⟨hv,hh,ho,hr⟩,hb⟩ := hy hx
  rw [← pay_orig hk] at hv
  have hm' := H_mass (α_pos c).le (α_cap g l)
  have he' : (Strip.band g ∪ post g l y) ≤ᵐ[volume] outSet h i y := by
    filter_upwards [hb] with z hz h'
    exact hz (h'.elim And.left (fun h => a.term.sel.orient.trans_lt h.1.1))
  have hz : volume.real (outSet h i y)≤1-t g := (len_ae (hh hi hx.1).out_small).trans_eq (length _)
  have hu := increase (inc_meas hk i y) (out_meas hk i y) (H_meas _ _ _)
    (measurableSet_Ioo.union (post_meas a.flat.meas l y)) (n_int hk i) (d_int hk y)
    ((integrable_const (i₀ g l)).add (right_bd a.flat.meas l).int) he'
    (mass_union (H_meas _ _ _) (fun _ hx => hx.1.2) (ho hi hx.1).2.2.1 hm') hz
    (by filter_upwards [hr,right_range a b c] with z hz hh h'
        exact ⟨add_nonneg (i_pos c).le (hh h').1,(hz h'.1 hi).1 h'⟩) hv
  simp only [Pi.add_apply] at hu
  rw [integral_add (integrable_const _) (right_bd a.flat.meas l).int.integrableOn,
    setIntegral_const,smul_eq_mul,hm'] at hu
  exact hu

theorem trial_pre (d:Border g l) :
    ∀ᵐ x:I,x∈J g l \ rightSet g l →
      (∫ z in pre g l x, N h z x-(1-((l:ℝ)+β g l))) ≤
        β g l*j₀ g l+A₀ g l := by
  have hk := c.blocks.meas
  have hm := ResetData.response hk c.blocks.opt
    (fun p => inc h p.1 p.2 \ (pre g l p.1))
    (fun p => outSet h p.1 p.2 ∪ leftSet g l)
    (((event_meas hk).preimage (measurable_snd.prodMk measurable_fst)).diff
      ((measurableSet_Ioo.preimage measurable_snd).inter (measurableSet_eq_fun
        ((miss_prior_bd a.flat.meas g l).meas.comp (measurable_snd.prodMk measurable_fst.fst)) measurable_const)))
    (((event_meas hk).preimage (measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk measurable_snd))).union ((H_meas _ _ _).preimage measurable_snd))
  have he := edges_cash a b c d
  filter_upwards [low_D a b c d (hm.and ((pair_data a b c).and
    (he.and (measurePreserving_snd.quasiMeasurePreserving.ae (ae_fwd he)))))] with x hy hx
  obtain ⟨i,hi,⟨hv,hh,ho,hr⟩,hb⟩ := hy hx
  rw [← pay_orig hk] at hv
  have hw : worth (D h i) (fun z=>N h z x) (outSet h x i ∪ leftSet g l)
      (inc h x i \ (pre g l x)) ≤
      worth (D h i) (fun z=>N h z x) (outSet h x i) (inc h x i) := by
    unfold pay at hv
    unfold worth
    linarith only [hv]
  have hm' := H_mass (β_pos a c).le (β_cap g l)
  have he' : (pre g l x) ≤ᵐ[volume] inc h x i := hb.mono fun _ hz h' => hz h'.1.1
  have hz : volume.real (inc h x i)≤1-q g := (len_ae (hh hx.1 hi).inc_small).trans_eq (length _)
  have hu := increase (out_meas hk x i) (inc_meas hk x i) (H_meas _ _ _)
    (pre_meas a.flat.meas l x) (d_int hk i) (n_int hk x)
    ((integrable_const (j₀ g l)).add (left_bd a.flat.meas l).int) he'
    (mass_union (H_meas _ _ _) (fun _ hx => hx.1.2) (ho hx.1 hi).2.2.2 hm') hz
    (by filter_upwards [hr,left_range a b c] with z hz hh h'
        exact ⟨add_nonneg (j_pos c).le (hh h').1,(hz hi h'.1).2.1 h'⟩) hw
  simp only [Pi.add_apply] at hu
  rw [integral_add (integrable_const _) (left_bd a.flat.meas l).int.integrableOn,
    setIntegral_const,smul_eq_mul,hm'] at hu
  exact hu

#print axioms trial_pre
#print axioms trial_post




end Colouring.Continuum.Residual.Arms
