import StrictIntervalMean

/-! R11. Compute the mass removed with the low class using the paired interval count at zero. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)


open Removal

lemma cube_ae {S T : Set I} (he : S =ᵐ[volume] T) : hcube S =ᵐ[volume] hcube T := by
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae he,
    measurePreserving_snd.quasiMeasurePreserving.ae (measurePreserving_fst.quasiMeasurePreserving.ae he),
    measurePreserving_snd.quasiMeasurePreserving.ae (measurePreserving_snd.quasiMeasurePreserving.ae he)]
    with v hx hy hz
  simp only [hcube,mem_prod,hx,hy,hz]

lemma top_piece (g h:Rule) (hh₀ : Measurable h) :
    Tree.M (piece g h 1) = (1-t g)^3 - Tree.M (retained (event h) (small g)) := by
  let S := Ioc (small g) 1
  let F := retained (event h) (small g)
  have he : Ioo (small g) 1 =ᵐ[volume] S := by
    filter_upwards [volume.ae_ne (1:I)] with x hx
    apply propext
    exact ⟨fun h => ⟨h.1,h.2.le⟩,fun h => ⟨h.1,lt_of_le_of_ne h.2 hx⟩⟩
  have hh : piece g h 1 =ᵐ[volume] (hcube S \ F) := by
    filter_upwards [cube_ae he] with v hv
    apply propext
    change v∈(event h)ᶜ ∩ hcube (Ioo (small g) 1) ↔
      v ∈ hcube S ∧ v ∉ event h ∩ hcube S
    rw [mem_inter_iff,mem_inter_iff,hv,mem_compl_iff]
    tauto
  have hm : volume.real S=1-t g := by rw [← measureReal_congr he,massIoo (small g).2.2];rfl
  have hs : MeasurableSet (hcube S) :=
    measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)
  have hc : volume.real (hcube S)=(1-t g)^3 := by
    rw [hcube,Tree.vprod,Tree.vprod,hm];ring
  have hj : F ⊆ hcube S := inter_subset_right
  have hn : MeasurableSet F := (event_meas hh₀).inter hs
  rw [Tree.M,measureReal_congr hh,measureReal_sdiff hj hn,hc];rfl

include a b
lemma low_classes :
    Tree.M (event g) - Tree.M (retained (event g) (small g)) =
      t g*(1-t g*q g)+t g*(q g-t g)*(1-q g)-t g*area f := by
  have ht : ((0:I):ℝ)<t g := tpos a.term.sel
  have hσ : σ (0:I) = 1 := by simp
  have he : OneFlat.S g 0 =ᵐ[volume] univ := by
    filter_upwards [volume.ae_ne (0:I),volume.ae_ne (1:I),volume.ae_ne (small g)]
      with x h₀ h₁ hs
    apply propext
    refine iff_of_true ?_ trivial
    rcases lt_or_gt_of_ne hs with h|h
    · exact .inl ⟨lt_of_le_of_ne x.2.1 h₀.symm,h⟩
    exact .inr ⟨h,by rw [hσ]; exact lt_of_le_of_ne x.2.2 h₁⟩
  have he' : event g ∩ hcube (OneFlat.S g 0) =ᵐ[volume] event g := by
    filter_upwards [cube_ae he] with v hv
    rw [mem_inter_iff,hv]
    simp [hcube]
  have hr : OneFlat.P g 0 =ᵐ[volume] Ioc (small g) 1 := by
    rw [OneFlat.P,hσ]
    filter_upwards [volume.ae_ne (1:I)] with x hx
    apply propext
    exact ⟨fun h => ⟨h.1,le_of_lt h.2⟩,fun h => ⟨h.1,lt_of_le_of_ne h.2 hx⟩⟩
  have hr' : OneFlat.R₀ g 0 =ᵐ[volume] retained (event g) (small g) := by
    filter_upwards [cube_ae hr] with v hv
    exact congrArg (v∈event g ∧ ·) hv
  have h₁ := (stats_congr (he'.symm.trans (OneFlat.triple_count a b ht))).1
  rw [OneFlat.hit_mass a ht,OneFlat.A_mass a b ht,OneFlat.B_mass a ht,
    (stats_congr hr').1,show ((0:I):ℝ)=0 from rfl] at h₁
  linarith only [h₁]

#print axioms low_classes


end Colouring.Continuum.Residual
