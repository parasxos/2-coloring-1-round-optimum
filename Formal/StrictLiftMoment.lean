module

public import StrictLiftBox

@[expose] public section


/-! W11–W18. Four sampled labels with a common bounded density realize the homogeneous score. -/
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

variable (hv:Bounded v)
include hv
theorem joint_cube (hs:MeasurableSet S) (hf:Bounded F) :
    joint v S F=∫ z:Tree.Quad in S ×ˢ S ×ˢ S ×ˢ S,
      Tree.power₄ v z*(F (Tree.left z)*F z.2) := by
  let G:=fun z:Tree.Quad=>Tree.power₄ v z*(F (Tree.left z)*F z.2)
  have hg : Bounded G := (pow4 hv).mul ((hf.comp Tree.left_meas).mul (hf.comp measurable_snd))
  rw [Measure.volume_eq_prod (α:=I) (β:=T),←Measure.prod_restrict,integral_prod_symm _
    (by rw [Measure.prod_restrict,←Measure.volume_eq_prod];exact hg.int.integrableOn)]
  have he : (fun p:T => ∫ x in S,G (x,p)) = fun p=>power₃ v p*
      (before v S F (p.1,p.2.1)*F p) := by
    funext p
    rw [before,←integral_mul_const,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [G,Tree.power₄,Tree.left,power₃,power₂]
    ring
  change joint v S F=∫ p in S ×ˢ S ×ˢ S,∫ x in S,G (x,p)
  rw [he,←box_after hv (((before_bd hv hs hf).comp
    (measurable_fst.prodMk measurable_snd.fst)).mul hf) _ _ hs]
  apply box_congr v hs hs
  filter_upwards with p _ _
  rw [after,after,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

lemma budget_def (hh:Measurable h) :
    (∫ p,Tree.power₄ v p*Tree.payoff 1 (event h) p) =
      value v univ (bits h) (mass v univ) - mass v univ^4*Hessian.value h := by
  have hb:=Collapse.bbits hh
  have hi := pow4 hv
  have he (p:Tree.Quad) :
      Tree.payoff 1 (event h) p = bits h p.2-(bits h (Tree.left p)*bits h p.2)-Hessian.value h := by
    by_cases h₁: Tree.left p∈event h <;> by_cases h₂:p.2∈event h <;>
      simp [Tree.payoff,bits,Tree.both,h₁,h₂,Hessian.value]
  simp_rw [he,mul_sub]
  rw [integral_sub ((hi.mul (hb.comp measurable_snd)).sub (hi.mul
      ((hb.comp Tree.left_meas).mul (hb.comp measurable_snd)))).int
      (hi.mul (Bounded.const _)).int,
    integral_sub (hi.mul (hb.comp measurable_snd)).int (hi.mul
      ((hb.comp Tree.left_meas).mul (hb.comp measurable_snd))).int,
    integral_mul_const,value,joint_cube hv MeasurableSet.univ hb,←pow4_total (v:=v) univ]
  simp only [univ_prod_univ,Measure.restrict_univ]
  congr 2
  rw [triple,mass,univ_prod_univ,univ_prod_univ,Measure.restrict_univ,Measure.restrict_univ,
    Measure.volume_eq_prod (α:=I) (β:=T),←integral_prod_mul v (fun p=>power₃ v p*bits h p)]
  exact integral_congr_ae (Eventually.of_forall fun x=>by unfold Tree.power₄ power₃ power₂;ring)

#print axioms joint_cube
#print axioms budget_def


end Colouring.Continuum.Residual.Arms.Lift
