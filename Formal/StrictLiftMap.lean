module

public import StrictLiftChild

@[expose] public section


/-! W11–W18. Four-rank change of variables from the parent to the normalized child. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Lift
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)

open Hessian (W W_false W_true)
variable {v:I→ℝ} {S T₁ T₂:Set I} {V:Pair→ℝ} {F:T→ℝ}

open scoped ENNReal
open Colouring.Tree (weight power₄)

abbrev ι₄ (g:Rule) (l:I) := Prod.map (ι g l) (ι₃ g l)

lemma ι_integral₄ (hq:lowerCut g<σ l) {F:Tree.Quad→ℝ} (hf:Bounded F) :
    (∫ z in J g l ×ˢ J g l ×ˢ J g l ×ˢ J g l,F z)=Strip.L g l^4*∫ x,F (ι₄ g l x) := by
  have he := (ι_pres hq).prod (ι_pres₃ hq)
  rw [Measure.prod_restrict,Measure.prod_smul_left,Measure.prod_smul_right,
    smul_smul,←ENNReal.ofReal_mul (show 0≤Strip.L g l from sub_nonneg.mpr hq.le),
    ←pow_succ',←Measure.volume_eq_prod] at he
  rw [←he.map_eq,integral_map he.aemeasurable hf.meas.aestronglyMeasurable,
    integral_smul_measure,ENNReal.toReal_ofReal
      (pow_nonneg (show 0≤Strip.L g l from sub_nonneg.mpr hq.le) 4),smul_eq_mul]

variable {w:I→ℝ}
include a c
theorem inner_value (hv:Bounded v) (hw:Bounded w) (he:∀ᵐ z,v (ι g l z)=w z) (k:ℝ) :
    value v (J g l) (missing h) (Strip.L g l*k)=
      Strip.L g l^4*value w univ (bits (residual g l)) k := by
  have hq := (child_gap a c.blocks).1
  have hi : Bounded (missing h):=paid_bd c.blocks.meas
  have hb:=Swap.bits_map a c
  have ho : Measurable (residual g l):=residual_meas hq a.flat.meas
  have hp : ∀ᵐ z:T,power₃ v (ι₃ g l z)=power₃ w z := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae he,
      measurePreserving_snd.quasiMeasurePreserving.ae (measurePreserving_fst.quasiMeasurePreserving.ae he),
      measurePreserving_snd.quasiMeasurePreserving.ae (measurePreserving_snd.quasiMeasurePreserving.ae he)]
      with z h₁ h₂ h₃
    exact congrArg₂ (·*·) h₁ (congrArg₂ (·*·) h₂ h₃)
  have ht : MeasurePreserving Tree.left volume volume:=measurePreserving_snd.comp Tree.rot_pres
  have hy : ∀ᵐ z:Tree.Quad,power₄ v (ι₄ g l z)*(missing h (Tree.left (ι₄ g l z))*
      missing h (ι₄ g l z).2)=power₄ w z*(bits (residual g l) (Tree.left z)*bits (residual g l) z.2) := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae he,
      measurePreserving_snd.quasiMeasurePreserving.ae hp,ht.quasiMeasurePreserving.ae hb,
      measurePreserving_snd.quasiMeasurePreserving.ae hb] with z h₁ h₂ h₃ h₄
    exact congrArg₂ (·*·) (congrArg₂ (·*·) h₁ h₂) (congrArg₂ (·*·) h₃ h₄)
  have hu : ∀ᵐ z:T,power₃ v (ι₃ g l z)*missing h (ι₃ g l z)=power₃ w z*bits (residual g l) z :=
    (hp.and hb).mono fun _ hz=>congrArg₂ (·*·) hz.1 hz.2
  rw [value,value,triple,triple,joint_cube hv measurableSet_Ioo hi,
    joint_cube hw MeasurableSet.univ (Collapse.bbits ho),
    ι_integral₃ hq ((pow3 hv).mul hi),ι_integral₄ hq ((pow4 hv).mul
      ((hi.comp Tree.left_meas).mul (hi.comp measurable_snd))),integral_congr_ae hy,
    integral_congr_ae hu]
  simp only [univ_prod_univ,Measure.restrict_univ]
  ring

#print axioms inner_value

end Colouring.Continuum.Residual.Arms.Lift
