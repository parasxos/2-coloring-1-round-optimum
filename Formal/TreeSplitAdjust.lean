module

public import TreeSplitTail

@[expose] public section


/-! A09. The split gain for the ordinary law. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip.Split
open ZPlateau Colouring.Tree
open Collapse (Bounded bbits)

variable {f g h k : Rule} {e X s m l β r d : I} {w : I → ℝ} {Y Z : Set I}

lemma upper_one (g : Rule) : upper g 1 = 1-q g := by
  rw [upper,Pi.one_def,setIntegral_const,smul_eq_mul,mul_one,measureReal_def,unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (lowerCut g).2.2)]
  rfl

lemma base_one (g : Rule) : base g 1 = -u g := by
  rw [base,upper_one,upper_one,Pi.one_def,integral_const,probReal_univ,one_smul]
  change 1-(1-q g)-(1-t g) = -(1-q g-t g)
  ring

lemma gap (a : Endpoint f g e X s m) (hd : σ (firstLow f) ≤ d) : lowerCut g < d := by
  have hh : (firstLow f:ℝ) ≤ lowerCut (flipOuter g) := a.firstLow_term.leR
  exact lt_of_lt_of_le (show (lowerCut g:ℝ) < 1-(firstLow f:ℝ) from by
    linarith only [hh,a.flat.gap]) hd

theorem adjust_one (a : Endpoint f g e X s m) (hd : σ (firstLow f) ≤ d) (hr : d ≤ r) :
    adjust g r d 1 = u f*((r:ℝ)-d-(q f-t f))+area f-area (flipOuter f) := by
  have hq := gap a hd
  rw [adjust,adjust_form a.firstLow_term.flip Bounded.one (c:=1) hd (fun _ _ _ _ _ => rfl),
    adjust_form a.firstLow_term Bounded.one (c:=1) (hd.trans hr) (fun _ _ _ _ _ => rfl),
    base_one,a.u_eq]
  simp only [Pi.one_apply,one_mul]
  rw [setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one,
    massIoo ((Layer.order a).trans hq).le,massIoo (hq.le.trans hr)]
  change ((d:ℝ)-t g)* -u f-area (flipOuter g)-(((r:ℝ)-q g)* -u f-area g) = _
  rw [a.t_eq,a.q_eq,a.area_left,a.area_right]
  ring

#print axioms adjust_one
end Colouring.Continuum.Strip.Split
