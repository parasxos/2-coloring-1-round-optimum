module

public import StrictAnchorEdge

@[expose] public section


/-! W00. Additional actions beyond the trial contribute the positive part of their net price. -/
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

open Hessian (W W_false W_true K F₂ Z kernel)
open ResetData
variable (d:Regime g h l)

def extraL (g:Rule) (l x:I) := ∫ z in leftSet g l, max (rightCost g l x+leftCost g l z-K₀ g l) 0
def extraR (g:Rule) (l y:I) := ∫ z in rightSet g l, max (rightCost g l z+leftCost g l y-K₀ g l) 0
def extra (g:Rule) (l x:I) := extraL g l x+extraR g l x

lemma mark_delta {A B S:Set I} {d:ℝ} {F G:I→ℝ}
    (ha:MeasurableSet A) (hb:MeasurableSet B) (hs:MeasurableSet S) (hi:Integrable F volume)
    (he:∀ᵐ z:I, (z∉S → (z∈A ↔ z∈B)) ∧ (z∈S → z∈B ∧ G z=F z-d ∧
      (z∈A → F z≤d) ∧ (z∉A → d≤F z))) :
    volume.real A*d-(∫ z in A,F z)-(volume.real B*d-(∫ z in B,F z)) =
      ∫ z in S,max (G z) 0 := by
  have hh : Integrable (fun z=>d-F z) volume := (integrable_const d).sub hi
  rw [←smul_eq_mul,←setIntegral_const,←smul_eq_mul,←setIntegral_const,
    ←integral_sub (integrable_const _) hi.integrableOn,
    ←integral_sub (integrable_const _) hi.integrableOn,
    ←integral_indicator ha,←integral_indicator hb,←integral_indicator hs,
    ←integral_sub (hh.indicator ha) (hh.indicator hb)]
  apply integral_congr_ae
  filter_upwards [he] with z hz
  by_cases h:z∈S
  · obtain ⟨hb,he,h₁,h₂⟩ := hz.2 h
    rw [indicator_of_mem hb,indicator_of_mem h,he]
    by_cases hw:z∈A
    · rw [indicator_of_mem hw,sub_self,max_eq_right (sub_nonpos.mpr (h₁ hw))]
    rw [indicator_of_notMem hw,max_eq_left (sub_nonneg.mpr (h₂ hw))]
    ring
  rw [indicator_of_notMem h]
  by_cases hw:z∈A
  · rw [indicator_of_mem hw,indicator_of_mem ((hz.1 h).mp hw),sub_self]
  rw [indicator_of_notMem hw,indicator_of_notMem (mt (hz.1 h).mpr hw),sub_self]

#print axioms mark_delta


end Colouring.Continuum.Residual.Arms
