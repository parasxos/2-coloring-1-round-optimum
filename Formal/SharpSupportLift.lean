module

public import SharpSupportHalves

@[expose] public section


/-! W03. Extend a density from the reflected interval and cancel
its entire mass on the last parent strip. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open Strip Hessian
open Collapse (Bounded bbits)
variable {h:Rule} {b:I→ℝ}

open Half ZPlateau Large
variable {g:Rule} {l v w:I} {F:I→ℝ}

lemma take_mass {p:I→ℝ} (hm:Measurable p) (x:I) :
    (∫ y,p (reflectLow x y))=∫ y,p y := by
  have he := integral_map (reflectLow_pres x).aemeasurable hm.aestronglyMeasurable
  rw [(reflectLow_pres x).map_eq] at he
  exact he.symm

def lifted (l w:I) (F:I→ℝ) (x:I) :=
  F (reflectLow (σ l) x) - (E₁ l w).indicator (fun _ => (∫ y,F y)/((w:ℝ)-σ l)) x

variable (hv:(v:ℝ)≤Strip.L g l) (hw:σ l<w) (hb:Bounded F)
    (hs:∀ x, x∉Ioo (0:I) v → F x=0)

include hv hb hs
lemma apply_lift (T:I→ℝ) (ht:Measurable T) :
    (∫ x in H g l v,lifted l w F x*T x)=moment F (fun y=>T (reflectLow (σ l) y)) := by
  let G := fun y => F y*T (reflectLow (σ l) y)
  have hg : Measurable G := hb.meas.mul (ht.comp (reflectLow_meas _))
  change _ = ∫ y,G y
  rw [←take_mass hg (σ l),←integral_indicator (H_meas ..)]
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [G,reflectLow_involution _ _]
  by_cases hx : x∈H g l v
  · rw [indicator_of_mem hx,lifted,indicator_of_notMem
      (show x∉E₁ l w from fun h => h.1.not_gt hx.1.2),sub_zero,reflectLow_involution]
  rw [indicator_of_notMem hx,hs _ (mt (turn_iff hv x).mp hx),zero_mul]

include hw
lemma lift_shift : Shift g l w v (lifted l w F) (∫ x,F x) := by
  have h₁ := hb.comp (reflectLow_meas (σ l))
  have h₂ : Bounded ((E₁ l w).indicator (fun _ => (∫ y,F y)/((w:ℝ)-σ l))) :=
    (Bounded.const _).indicator measurableSet_Ioo
  refine ⟨h₁.sub h₂,?_,?_,?_⟩
  · unfold lifted
    erw [integral_sub h₁.int h₂.int,take_mass hb.meas (σ l),
      integral_indicator measurableSet_Ioo,setIntegral_const,smul_eq_mul,massIoo hw.le,
      mul_div_cancel₀ _ (sub_pos.mpr (show (σ l:ℝ)<w from hw)).ne',sub_self]
  · simpa only [moment,mul_one] using apply_lift (w:=w) hv hb hs (fun _ => 1) measurable_const
  intro x hx
  by_contra! h
  exact hx (by rw [lifted,hs _ (mt (turn_iff hv x).mp h.1),indicator_of_notMem h.2,sub_zero])

#print axioms lift_shift
end Colouring.Continuum.Residual.Arms
