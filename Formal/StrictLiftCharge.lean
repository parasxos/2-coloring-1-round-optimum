module

public import StrictLiftAverage

@[expose] public section


/-! W11–W18. Subtract explicit price and total corrections from the six placements. -/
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
open Collapse (bbits)
open Hessian (m₁)

def matrix (F:Pair→ℝ) (v w:I→ℝ) := ∫ p:Pair,v p.1*w p.2*F p
def bill (k:Rule) (r:I) (δ:ℝ) (v:I→ℝ) :=
  matrix (kernel k r) v v+δ*Hessian.avg v (m₁ k)

variable (hf:Measurable f) (hv:Bounded v)
include hf hv
lemma quad_mean (r:I) (δ:ℝ) :
    quad (fun x=>(δ*x-(r:ℝ))*triple (weight v x) univ (bits f)) =
      δ*Hessian.avg v (m₁ f)-(r:ℝ)*matrix (two f) v v := by
  simp only [triple,univ_prod_univ,Measure.restrict_univ,←integral_const_mul]
  have hb:=bbits hf
  erw [quad_push _ (fun x=>(((pow3 (wt_bd hv x)).mul hb).int.const_mul _)),
    ←take₁_avg hf hv,show matrix (two f) v v=_ from (take₂_avg hf hv).symm,
    ←integral_const_mul,←integral_const_mul,
    ←integral_sub (((take₁_bd hv).mul hb).int.const_mul _) (((take₂_bd hv).mul hb).int.const_mul _)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [quad,weight,power₃,power₂,take₁,take₂]
  ring

lemma term_matrix (r:I) :
    Tree.quadratic 1 (event f) v =
    matrix (kernel f r) v v+(r:ℝ)*matrix (two f) v v+
      (∫ x,v x)*Hessian.avg v (m₁ f)-6*Hessian.value f*(∫ x,v x)^2 := by
  have hw:=pow2 hv
  have hm:=hw.mul ((Hessian.m₁_bd hf).comp measurable_snd)
  have he:=hw.mul (kernel_bd hf r)
  have ht:=hw.mul (two_bd hf)
  have h₁:(∫ p:Pair,power₂ v p*m₁ f p.2)=(∫ x,v x)*Hessian.avg v (m₁ f) := by
    simp only [power₂,mul_assoc,Measure.volume_eq_prod (α:=I) (β:=I)]
    exact integral_prod_mul v (fun z=>v z*m₁ f z)
  have h₂:(∫ p:Pair,power₂ v p)=(∫ x,v x)^2 := by
    rw [Measure.volume_eq_prod (α:=I) (β:=I),pow_two]
    exact integral_prod_mul v v
  rw [Hessian.terms hf hv,←h₁,←h₂,matrix,matrix,←integral_const_mul,←integral_const_mul]
  erw [←integral_add he.int (ht.int.const_mul _),
    ←integral_add (he.int.add (ht.int.const_mul _)) hm.int,
    ←integral_sub ((he.int.add (ht.int.const_mul _)).add hm.int) (hw.int.const_mul _)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Pi.add_apply,kernel_eq hf,Hessian.term,two,power₂];ring

#print axioms quad_mean
#print axioms term_matrix

end Colouring.Continuum.Residual.Arms.Lift
