module

public import StrictLiftData

@[expose] public section


/-! W11–W18. Signed products and the two orders of the shared-pair integral. -/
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

variable {G:Pair→ℝ}
lemma box_const (v:I→ℝ) (S T₁:Set I) (C:ℝ) :
    box v S T₁ (fun _=>C) = mass v S*mass v T₁*C := by
  rw [box,integral_mul_const,Measure.volume_eq_prod,←Measure.prod_restrict]
  exact congrArg (·*C) (integral_prod_mul v v)

lemma box_congr (v:I→ℝ) (hs:MeasurableSet S) (ht:MeasurableSet T₁)
    (he:∀ᵐ p:Pair,p.1∈S→p.2∈T₁→V p=G p) : box v S T₁ V=box v S T₁ G := by
  refine setIntegral_congr_ae (hs.prod ht) ?_
  filter_upwards [he] with p hp h
  exact congrArg (power₂ v p*·) (hp h.1 h.2)

lemma box_scale (v:I→ℝ) (S T₁:Set I) (C:ℝ) (V:Pair→ℝ) :
    box v S T₁ (fun p=>C*V p) = C*box v S T₁ V := by
  rw [box,box,←integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _=>by ring)

variable (hv:Bounded v)
include hv
lemma box_add (hV:Bounded V) (hG:Bounded G) :
    box v S T₁ (fun p=>V p+G p) = box v S T₁ V+box v S T₁ G := by
  simp only [box,mul_add]
  rw [integral_add ((pow2 hv).mul hV).int.integrableOn ((pow2 hv).mul hG).int.integrableOn]

lemma box_sub (hV:Bounded V) (hG:Bounded G) :
    box v S T₁ (fun p=>V p-G p) = box v S T₁ V-box v S T₁ G := by
  simp only [box,mul_sub]
  rw [integral_sub ((pow2 hv).mul hV).int.integrableOn ((pow2 hv).mul hG).int.integrableOn]

lemma box_parts (hV:Bounded V) (h₁:MeasurableSet T₁) (h₂:MeasurableSet T₂)
    (hd:Disjoint T₁ T₂) (he:S=ᵐ[volume] T₁∪T₂) :
    box v S S V=box v T₁ T₁ V+box v T₁ T₂ V+(box v T₂ T₁ V+box v T₂ T₂ V) :=
  set_parts ((pow2 hv).mul hV) h₁ h₂ hd he

lemma box_before (hf:Bounded F) (S T₁ T₂:Set I) :
    box v T₁ T₂ (before v S F)=(∫ p in S ×ˢ T₁ ×ˢ T₂,power₃ v p*F p) := by
  rw [box,triple_first ((pow3 hv).mul hf)]
  apply integral_congr_ae
  filter_upwards with p
  rw [before,←integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x=>by unfold power₃;ring)

lemma box_after (hf:Bounded F) (S T₁:Set I) (ht:MeasurableSet T₂) :
    box v S T₁ (after v T₂ F)=(∫ p in S ×ˢ T₁ ×ˢ T₂,power₃ v p*F p) := by
  rw [box,triple_last ((pow3 hv).mul hf) ht]
  apply integral_congr_ae
  filter_upwards with p
  rw [after,←integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x=>by unfold power₃ power₂;ring)

#print axioms box_before
#print axioms box_after


end Colouring.Continuum.Residual.Arms.Lift
