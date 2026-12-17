module

public import StrictLiftKernel

@[expose] public section


/-! W11–W18. Extraction of the homogeneous parent quadratic from the five signed scores. -/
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

open Colouring.Tree (weight power₄)

lemma quad_scale (a k:ℝ) (P:ℝ→ℝ) (b c d e f:ℝ)
    (hp:∀ x,P x=b+x*c+x^2*d+x^3*e+x^4*f) :
    quad (fun x=>a*P (x*k))=a*k^2*d := by
  simp only [quad,hp]
  ring

lemma quad_push {α:Type} [MeasureSpace α] (P:ℝ→α→ℝ) (hp:∀ x,Integrable (P x) volume) :
    quad (fun x=>∫ y,P x y)=∫ y,quad (fun x=>P x y) := by
  unfold quad
  have ha:= ((hp 1).add (hp (-1))).const_mul (16:ℝ)
  have hb:= (hp 2).add (hp (-2))
  erw [integral_div,integral_sub (ha.sub hb) ((hp 0).const_mul _),
    integral_sub ha hb,integral_const_mul,integral_const_mul,
    integral_add (hp 1) (hp (-1)),integral_add (hp 2) (hp (-2))]

lemma wt_bd (hv:Bounded v) (x:ℝ) : Bounded (weight v x) :=
  (Bounded.const _).add ((Bounded.const _).mul hv)

theorem quad_pay (hf:Measurable f) (hv:Bounded v) :
    quad (fun x=>∫ p,power₄ (weight v x) p*Tree.payoff 1 (event f) p) =
      Tree.quadratic 1 (event f) v := by
  have he (x:ℝ) : Integrable (fun p=>power₄ (weight v x) p*Tree.payoff 1 (event f) p) volume := by
    have hu : Bounded (Tree.payoff 1 (event f)) := by
      have e : Tree.payoff 1 (event f) = fun p=>Hessian.raw f p.1 p.2.1 p.2.2.1 p.2.2.2 :=
        funext fun p=>(Hessian.raw_pay f p).symm
      rw [e]; exact Hessian.raw_bd hf
    exact ((pow4 (wt_bd hv x)).mul hu).int
  have hh (x:ℝ) :
      (∫ p,power₄ (weight v x) p*Tree.payoff 1 (event f) p)=
        ∫ y,power₄ (weight v x) (Tree.order4 y)*Tree.field 1 (event f) y := by
    rw [←Tree.order4_pres.map_eq]
    erw [integral_map Tree.order4_pres.aemeasurable
      ((pow4 (wt_bd hv x)).meas.mul (Tree.payoff_meas (event_meas hf) 1)).aestronglyMeasurable]
    try rfl
  simp_rw [hh]
  erw [quad_push _ (fun x=>Tree.order4_pres.integrable_comp_of_integrable (he x))]
  apply integral_congr_ae
  filter_upwards with y
  simp only [Function.comp_apply,quad,weight,power₄,Tree.order4,Tree.field,Tree.twoSlots]
  ring

#print axioms quad_pay

end Colouring.Continuum.Residual.Arms.Lift
