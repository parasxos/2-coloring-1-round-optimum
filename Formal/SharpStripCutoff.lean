module

public import SharpStripLayer

@[expose] public section


/-! A07. Exact measure of each vertical cutoff section. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
open Collapse (Bounded)

variable {f g h : Rule} {e X s m l z ξ : I} {p : Blocks} {w : I → ℝ}

lemma j_mass (a : Endpoint f g e X s m) (b : Prefix f g h l p) :
    volume.real (J g l)=L g l := massIoo (child_gap a b).1.le

lemma zero_bd : Bounded (0 : I → ℝ) := Bounded.const 0

lemma Z_zero (g : Rule) (hz : z ≤ edge g) : Z g z=0 :=
  C_zero g (d:=0) (Eventually.of_forall fun _ _ => le_rfl) (by rw [add_zero];exact hz)

lemma Z_bd (g : Rule) : Bounded (Z g) := C_bd g zero_bd
lemma mid_bd (g : Rule) : Bounded (mid g) := (Bounded.const _).add (Z_bd g)
lemma last_bd (g : Rule) (hw : Bounded w) : Bounded (last g w) :=
  ((Bounded.const _).add (exc_bd g)).add (C_bd g hw)

variable (a : Endpoint f g e X s m) (b : Prefix f g h l p)
include a b

lemma section_length (hξ : ξ∈band g) (hw : w ξ ∈ Icc 0 (q g-t g)) :
    (∫ z in J g l, cutoff g w z ξ) = (t g-l)-μ g ξ+w ξ := by
  let c := 1-(t g-μ g ξ+w ξ)
  have hc : q g ≤ c := by
    have hu : 0 ≤ μ g ξ := measureReal_nonneg
    have hq : q g<0.476 := a.q_eq.trans_lt a.trim.2.1
    unfold c
    linarith only [hq,hw.2,hu]
  have hc' : c ≤ (σ l:ℝ) := by
    have hm : μ g ξ ≤ t g-l := exc_le a.firstLow_term.flip b.flat hξ.1
    unfold c
    rw [unitInterval.coe_symm_eq]
    linarith only [hw.1,hm]
  let r : I := ⟨c,(lowerCut g).2.1.trans hc,hc'.trans (σ l).2.2⟩
  have he : (fun z => cutoff g w z ξ) = (Ioi r).indicator (1:I→ℝ) := by
    funext z
    have hh : 1-(z:ℝ)<t g-μ g ξ+w ξ ↔ r<z := by
      change _ ↔ 1-(t g-μ g ξ+w ξ)<(z:ℝ)
      constructor <;> intro <;> linarith
    by_cases hz : r<z
    · simp [cutoff,hz,hh.mpr hz]
    simp [cutoff,hz,mt hh.mp hz]
  have hr : Ioi r ∩ J g l = Ioo r (σ l) :=
    Set.ext fun _ => ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(show lowerCut g ≤ r from hc).trans_lt h.1,h.2⟩⟩
  rw [he,integral_indicator_one measurableSet_Ioi,measureReal_def,Measure.restrict_apply measurableSet_Ioi,
    hr,← measureReal_def,massIoo (show r ≤ σ l from hc'),unitInterval.coe_symm_eq]
  change 1-(l:ℝ)-(1-(t g-μ g ξ+w ξ)) = _
  ring

theorem C_total (hw : Bounded w) (hh : ∀ᵐ ξ, ξ ∈ band g → w ξ ∈ Icc 0 (q g-t g)) :
    (∫ z in J g l, C g w z) = (t g-l)*(q g-t g)-area (flipOuter f)+(∫ ξ in band g, w ξ) := by
  have hi : Integrable (Function.uncurry (cutoff g w))
      ((volume.restrict (J g l)).prod (volume.restrict (band g))) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact (cutoff_bd g hw).int.integrableOn
  unfold C
  rw [integral_integral_swap (f:=cutoff g w) hi]
  have he := setIntegral_congr_ae (μ:=volume) (f:=fun ξ => ∫ z in J g l, cutoff g w z ξ)
    (g:=fun ξ => t g-l-μ g ξ+w ξ) (show MeasurableSet (band g) from measurableSet_Ioo)
    (hh.mono fun _ h hξ => section_length a b hξ (h hξ))
  have hm : Bounded (μ g) := exc_bd (flipOuter g)
  rw [he,integral_add ((Bounded.const _).sub hm).int.integrableOn hw.int.integrableOn,
    integral_sub (integrable_const _) hm.int.integrableOn,
    setIntegral_const,smul_eq_mul,band_mass a.term.sel,mul_comm (q g-t g),μ_total a]

lemma Z_total :
    (∫ z in High g l, Z g z) = (t g-l)*(q g-t g)-area (flipOuter f) := by
  have he := C_total a b zero_bd (Eventually.of_forall fun ξ _ =>
    ⟨le_rfl,sub_nonneg.mpr (show t g≤q g from a.term.sel.orient)⟩)
  have hh : (∫ z in Low g, Z g z)=0 := by
    apply integral_eq_zero_of_ae
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun _ hz => Z_zero _ hz.2.le
  change (∫ z in J g l, Z g z) = _ at he
  rw [split_interval (Z_bd g).int (left_core a.term.sel).le (right_core a b),hh,zero_add] at he
  simpa using he

#print axioms C_total
#print axioms Z_total
end Colouring.Continuum.Strip
