module

public import StrictLiftBandPair

@[expose] public section


/-! W11–W18. Contract the two interface charges using the free rank. -/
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

lemma double_first (v:I→ℝ) (S T₁:Set I) (f:I→ℝ) :
    box v S T₁ (fun p=>f p.1) = mass v T₁*(∫ x in S,v x*f x) := by
  rw [box,mul_comm,Measure.volume_eq_prod,←Measure.prod_restrict,
    show (∫ x in S,v x*f x)*mass v T₁ = ∫ p:Pair,v p.1*f p.1*v p.2
      ∂(volume.restrict S).prod (volume.restrict T₁) from (integral_prod_mul (fun x=>v x*f x) v).symm]
  exact integral_congr_ae (Eventually.of_forall fun x=>by unfold power₂;ring)

lemma markA_bd (hg:Measurable g) (l:I) : Bounded (markA g l) :=
  (incoming_bd hg l).comp (measurable_fst.prodMk measurable_snd.fst)

lemma mark_box (hv:Bounded v) (hg:Measurable g) (l:I) :
    box v (J g l) (Strip.band g) (before v (J g l) (markA g l))=
      mass v (Strip.band g)*box v (J g l) (J g l) (incomingTrace g l) := by
  rw [box_before hv (markA_bd hg l),←box_after hv (markA_bd hg l) _ _ measurableSet_Ioo,
    ←box_scale]
  congr 1
  funext p
  rw [after]
  rw [mass,←integral_mul_const]
  rfl

lemma band_box (v:I→ℝ) (g:Rule) (l:I) :
    box v (J g l) (Strip.band g) (fun p=>Swap.bandBit g l p.1)=
      mass v (Strip.band g)*mass v (leftSet g l) := by
  rw [double_first,band_weight]

lemma pieces (g:Rule) (l:I) : Disjoint (J g l) (Strip.band g) :=
  disjoint_left.mpr fun _ h h' => lt_asymm h.1 h'.2

#print axioms mark_box
#print axioms band_box

end Colouring.Continuum.Residual.Arms.Lift
