module

public import StrictSupportExchange

@[expose] public section


/-! W02. Incoming incidence at missing pairs off the right arm. -/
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
lemma sdiff_J {S:Set I} {w:ℝ} (hj:lowerCut g≤σ l) (hs:MeasurableSet S)
    (hu:volume.real (S∩J g l)=Strip.L g l-w) : volume.real (J g l \ S) = w := by
  have he : J g l \ S=J g l \ (S∩J g l) := by ext;simp
  rw [he,measureReal_sdiff inter_subset_right (hs.inter measurableSet_Ioo),hu,massIoo hj]
  unfold Strip.L q
  ring

lemma price_pair {A B:Set I} {W:Pair→ℝ} {w:ℝ} (ha:MeasurableSet A) (hb:MeasurableSet B)
    (hw:Measurable W) (he:∀ᵐ x:I,x∈A → ∀ᵐ y:I,y∈B → w≤W (x,y)) :
    ∀ᵐ v:Pair,v.1∈A → v.2∈B → w≤W v := by
  have hm : MeasurableSet {v:Pair|v.1∈A → v.2∈B → w≤W v} := by
    simp only [imp_iff_not_or]
    exact (ha.preimage measurable_fst).compl.union
      ((hb.preimage measurable_snd).compl.union (measurableSet_le measurable_const hw))
  rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae hm]
  filter_upwards [he] with x hx
  by_cases hh : x∈A
  · filter_upwards [hx hh] with y hy _ h
    exact hy h
  exact Eventually.of_forall fun _ h => (hh h).elim

include a b c
theorem in_charge (d:Border g l) {R:ℝ} (hb:Backward g h l R) :
    ∀ᵐ v:Pair,v.1∈H g l R → v.2∈J g l \ rightSet g l →
      1-q g-(β g l+A₀ g l/j₀ g l) ≤ N h v.2 v.1 := by
  apply price_pair (H_meas _ _ _) (measurableSet_Ioo.diff (H_meas _ _ _))
    ((Hessian.N_bd c.blocks.meas).meas.comp measurable_swap)
  have he := edges_cash a b c d
  filter_upwards [ae_rev (ae_before hb),ae_rev (pair_data a b c)] with r hr hp hx
  filter_upwards [hr,hp,ae_rev he,exchange_in a b c d r] with x h₀ hh hw hj hy
  have h₁ := hh hy.1 hx.1
  have hi : (∫ _ in J g l \ inc h x r,j₀ g l) ≤
      ∫ z in J g l \ inc h x r,N h z x-(1-((l:ℝ)+β g l)) := by
    refine setIntegral_mono_on_ae (integrable_const _) ((n_int c.blocks.meas x).sub
      (integrable_const _)).integrableOn (measurableSet_Ioo.diff (inc_meas c.blocks.meas _ _)) ?_
    filter_upwards [h₀,hw] with z hz hz' h'
    have hu : 1-q g≤N h z x := by
      rw [q,← length]
      apply len_ae
      filter_upwards [hz h'.1 hy.1 hx h'.2,(hz' h'.1 hy.1).2.2.1,volume.ae_ne (σ l)] with y h₁ h₂ hn h'
      exact (lt_or_gt_of_ne hn).elim (fun h => h₁ ⟨h',h⟩) (fun h=>h₂ h)
    unfold j₀ height Large.gap
    rw [show (edge g:ℝ)=1-t g from rfl,unitInterval.coe_symm_eq]
    linarith only [hu]
  rw [setIntegral_const,smul_eq_mul,sdiff_J (child_gap a c.blocks).1.le
    (inc_meas c.blocks.meas _ _) h₁.inc_mass] at hi
  change 1-q g-(β g l+A₀ g l/j₀ g l) ≤ N h x r
  rw [h₁.inc_eq]
  have hw : inMiss g l x r-β g l≤A₀ g l/j₀ g l :=
    (le_div_iff₀ (j_pos c)).mpr (by linarith only [hi,hj hy])
  linarith only [hw]

#print axioms in_charge


end Colouring.Continuum.Residual.Arms
