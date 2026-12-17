module

public import StrictLiftCharge

@[expose] public section


/-! W11–W18. Exact second derivative of an arbitrary signed residual reweighting. -/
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

open Colouring.Tree (weight)
open Hessian (m₁)

lemma quad_smul (t:ℝ) (P:ℝ→ℝ) : quad (fun x=>t*P x)=t*quad P := by unfold quad;ring
lemma mass_shift (hv:Bounded v) (x:ℝ) (S:Set I) :
    mass (weight v x) S=volume.real S+x*mass v S := by
  unfold mass weight
  rw [integral_add (integrable_const _) (hv.int.integrableOn.const_mul _),
    setIntegral_const,smul_eq_mul,mul_one,integral_const_mul]

theorem quad_child (hf:Measurable f) (hv:Bounded v) (r:I) (δ:ℝ) :
    quad (fun x=>value (weight v x) univ (bits f) (1-(r:ℝ)+δ*x)) = bill f r δ v := by
  let M:=∫ y,v y
  have he (x:ℝ) : value (weight v x) univ (bits f) (1-(r:ℝ)+δ*x) =
      (∫ p,Tree.power₄ (weight v x) p*Tree.payoff 1 (event f) p) +
      ((δ-M)*x-(r:ℝ))*triple (weight v x) univ (bits f)+
      (1+x*M)^4*Hessian.value f := by
    rw [budget_def (wt_bd hv x) hf,mass_shift hv,probReal_univ,show mass v univ=M from
      by rw [mass,Measure.restrict_univ],value,value]
    ring
  have hc : quad (fun x=>(1+x*M)^4*Hessian.value f)=6*M^2*Hessian.value f := by
    unfold quad;ring
  rw [funext he,quad_add,quad_add,quad_pay hf hv,quad_mean hf hv,hc,term_matrix hf hv,bill]
  unfold M
  ring

#print axioms quad_child

end Colouring.Continuum.Residual.Arms.Lift
