module

public import StrictWeightedData

@[expose] public section


/-! W07. Reflect and rescale the open residual, reusing the affine law. -/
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

open Colouring.Tree (expand expand_norm expand_meas affine)
open scoped ENNReal
def ι (g:Rule) (l x:I) := if hq:lowerCut g<σ l then Tree.expand hq (σ x) else (0:I)
lemma ae_smul_pos {α:Type} [MeasureSpace α] {p:α→Prop} {w:ℝ≥0∞} (hw:w≠0) :
    (∀ᵐ x ∂w • volume,p x) ↔ ∀ᵐ x,p x := by
  simp [ae_iff,hw]
variable (hq:lowerCut g<σ l)
include hq
lemma ι_val (x:I) : (ι g l x:ℝ)= (σ l:ℝ)-Strip.L g l*(x:ℝ) := by
  rw [ι,dite_eq_left hq]
  change q g+Strip.L g l*(σ x:ℝ)=_
  rw [unitInterval.coe_symm_eq,Strip.L]
  ring

lemma ι_meas : Measurable (ι g l) := by
  rw [show ι g l = Tree.expand hq ∘ σ from by funext x;rw [ι,dite_eq_left hq];rfl]
  exact (expand_meas hq).comp unitInterval.measurable_symm

lemma ι_antitone : Antitone (ι g l) := by
  intro x y he
  change (ι g l y:ℝ) ≤ (ι g l x:ℝ)
  rw [ι_val hq,ι_val hq]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (show (x:ℝ)≤y from he) (show 0≤Strip.L g l from sub_nonneg.mpr hq.le)) _

lemma ι_pres : MeasurePreserving (ι g l) (ENNReal.ofReal (Strip.L g l) • volume)
    (volume.restrict (J g l)) := by
  have hm : MeasurePreserving (Tree.expand hq) (ENNReal.ofReal (Strip.L g l) • volume)
      (volume.restrict (J g l)) := by
    refine ⟨expand_meas hq,?_⟩
    rw [J,Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    change Measure.map (Tree.expand hq) (ENNReal.ofReal (affine hq).w • volume)=_
    rw [←(affine hq).pres.map_eq,Measure.map_map (expand_meas hq) (affine hq).pres.measurable]
    have he : Tree.expand hq ∘ (affine hq).e =ᵐ[volume.restrict (affine hq).S] id := by
      filter_upwards [ae_restrict_mem (affine hq).ms] with x hx
      exact expand_norm hq hx
    rw [Measure.map_congr he,Measure.map_id]
    rfl
  have hs : MeasurePreserving σ (ENNReal.ofReal (Strip.L g l) • volume)
      (ENNReal.ofReal (Strip.L g l) • volume) :=
    ⟨unitInterval.measurable_symm,by rw [Measure.map_smul,unitInterval.measurePreserving_symm.map_eq];exact unitInterval.measurePreserving_symm.aemeasurable⟩
  rw [show ι g l = Tree.expand hq ∘ σ from by funext x;rw [ι,dite_eq_left hq];rfl]
  exact hm.comp hs

lemma ι_ae {P:I→Prop} (h:∀ᵐ x:I,P x) : ∀ᵐ x:I,P (ι g l x) :=
  (ae_smul_pos (ENNReal.ofReal_pos.mpr (show 0<Strip.L g l from sub_pos.mpr hq)).ne').mp
    ((ι_pres hq).quasiMeasurePreserving.ae (ae_restrict_of_ae h))

lemma ι_mem : ∀ᵐ x:I,ι g l x∈J g l :=
  (ae_smul_pos (ENNReal.ofReal_pos.mpr (show 0<Strip.L g l from sub_pos.mpr hq)).ne').mp
    ((ι_pres hq).quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ioo))

lemma ι_integral {F:I→ℝ} (hf:Bounded F) :
    (∫ z in J g l,F z)=Strip.L g l*∫ x,F (ι g l x) := by
  rw [←(ι_pres hq).map_eq,integral_map (ι_pres hq).aemeasurable hf.meas.aestronglyMeasurable,
    integral_smul_measure,ENNReal.toReal_ofReal (show 0≤Strip.L g l from sub_nonneg.mpr hq.le),
    smul_eq_mul]

#print axioms ι_pres
#print axioms ι_integral


end Colouring.Continuum.Residual.Arms
