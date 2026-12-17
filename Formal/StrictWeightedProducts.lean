module

public import StrictWeightedMap

@[expose] public section


/-! W07. Preserve the two and three rank sampling laws with exact Jacobians. -/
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

open scoped ENNReal
abbrev ι₂ (g:Rule) (l:I) := Prod.map (ι g l) (ι g l)
abbrev ι₃ (g:Rule) (l:I) := Prod.map (ι g l) (ι₂ g l)
variable (hq:lowerCut g<σ l)
include hq

lemma ι_pres₂ : MeasurePreserving (ι₂ g l) (ENNReal.ofReal (Strip.L g l^2) • volume)
    (volume.restrict (J g l ×ˢ J g l)) := by
  have he := (ι_pres hq).prod (ι_pres hq)
  rw [Measure.prod_restrict,Measure.prod_smul_left,Measure.prod_smul_right,
    smul_smul,←ENNReal.ofReal_mul (show 0≤Strip.L g l from sub_nonneg.mpr hq.le),
    ←sq,←Measure.volume_eq_prod] at he
  exact he

lemma ι_pres₃ : MeasurePreserving (ι₃ g l) (ENNReal.ofReal (Strip.L g l^3) • volume)
    (volume.restrict (J g l ×ˢ J g l ×ˢ J g l)) := by
  have he := (ι_pres hq).prod (ι_pres₂ hq)
  rw [Measure.prod_restrict,Measure.prod_smul_left,Measure.prod_smul_right,
    smul_smul,←ENNReal.ofReal_mul (show 0≤Strip.L g l from sub_nonneg.mpr hq.le),
    ←pow_succ',←Measure.volume_eq_prod] at he
  exact he

lemma ι_ae₂ {P:Pair→Prop} (h:∀ᵐ v:Pair,P v) : ∀ᵐ v:Pair,P (ι₂ g l v) :=
  (ae_smul_pos (ENNReal.ofReal_pos.mpr
    (pow_pos (show 0<Strip.L g l from sub_pos.mpr hq) 2)).ne').mp
    ((ι_pres₂ hq).quasiMeasurePreserving.ae (ae_restrict_of_ae h))

lemma ι_ae₃ {P:T→Prop} (h:∀ᵐ v:T,P v) : ∀ᵐ v:T,P (ι₃ g l v) :=
  (ae_smul_pos (ENNReal.ofReal_pos.mpr
    (pow_pos (show 0<Strip.L g l from sub_pos.mpr hq) 3)).ne').mp
    ((ι_pres₃ hq).quasiMeasurePreserving.ae (ae_restrict_of_ae h))

lemma ι_integral₂ {F:Pair→ℝ} (hf:Bounded F) :
    (∫ z in J g l ×ˢ J g l,F z)=Strip.L g l^2*∫ x,F (ι₂ g l x) := by
  rw [←(ι_pres₂ hq).map_eq,integral_map (ι_pres₂ hq).aemeasurable hf.meas.aestronglyMeasurable,
    integral_smul_measure,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]

lemma ι_integral₃ {F:T→ℝ} (hf:Bounded F) :
    (∫ z in J g l ×ˢ J g l ×ˢ J g l,F z)=Strip.L g l^3*∫ x,F (ι₃ g l x) := by
  rw [←(ι_pres₃ hq).map_eq,integral_map (ι_pres₃ hq).aemeasurable hf.meas.aestronglyMeasurable,
    integral_smul_measure,ENNReal.toReal_ofReal
      (pow_nonneg (show 0≤Strip.L g l from sub_nonneg.mpr hq.le) 3),smul_eq_mul]

#print axioms ι_ae₃
#print axioms ι_integral₃


end Colouring.Continuum.Residual.Arms
