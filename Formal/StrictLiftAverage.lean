module

public import StrictLiftTerms

@[expose] public section


/-! W11–W18. One-site and two-site conditional mean identities. -/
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
open Hessian (m₁ avg)

abbrev take₂ (v:I→ℝ) (p:T):ℝ := power₂ v p.2+power₂ v (p.1,p.2.1)+power₂ v (p.1,p.2.2)
abbrev take₁ (v:I→ℝ) (p:T):ℝ := v p.1+v p.2.2+v p.2.1

lemma take₁_bd (hv:Bounded v) : Bounded (take₁ v) :=
  ((hv.comp measurable_fst).add (hv.comp measurable_snd.snd)).add (hv.comp measurable_snd.fst)
lemma take₂_bd (hv:Bounded v) : Bounded (take₂ v) :=
  (((pow2 hv).comp measurable_snd).add ((pow2 hv).comp
    (measurable_fst.prodMk measurable_snd.fst))).add ((pow2 hv).comp
      (measurable_fst.prodMk measurable_snd.snd))

variable (hf:Measurable f) (hv:Bounded v)
include hf hv
lemma take₂_avg : (∫ p,take₂ v p*bits f p)=∫ z,power₂ v z*two f z := by
  let w:=pow2 hv
  have hb:=bbits hf
  have h₁:= (w.comp measurable_snd).mul hb
  have h₂:= (w.comp (measurable_fst.prodMk measurable_snd.fst)).mul hb
  have h₃:= (w.comp (measurable_fst.prodMk measurable_snd.snd)).mul hb
  have n:=w.mul (Hessian.N_bd hf)
  have d:=w.mul (Hessian.D_bd hf)
  have c:=w.mul (center_bd hf)
  simp only [take₂,two,add_mul,mul_add]
  erw [integral_add (h₁.add h₂).int h₃.int,integral_add h₁.int h₂.int,
    integral_add (n.add d).int c.int,integral_add n.int d.int,last_pair hf w,
    first_pair hf w,center_pair hf w]

lemma take₁_avg : (∫ p,take₁ v p*bits f p)=Hessian.avg v (m₁ f) := by
  have hb:=bbits hf
  have h₁:= (hv.comp measurable_fst).mul hb
  have h₂:= (hv.comp measurable_snd.snd).mul hb
  have h₃:= (hv.comp measurable_snd.fst).mul hb
  let n:=Hessian.N_bd hf
  let d:=Hessian.D_bd hf
  have i₁:= (hv.comp measurable_fst).mul d
  have i₂:= (hv.comp measurable_snd).mul n
  have i₃:= (hv.comp measurable_snd).mul d
  simp only [take₁,add_mul]
  erw [integral_add (h₁.add h₂).int h₃.int,integral_add h₁.int h₂.int,
    first_pair hf (hv.comp measurable_fst),last_pair hf (hv.comp measurable_snd),
    first_pair hf (hv.comp measurable_snd),Measure.volume_eq_prod (α:=I) (β:=I),
    integral_prod _ i₁.int,integral_prod_symm _ i₂.int,integral_prod_symm _ i₃.int]
  simp only [integral_const_mul]
  erw [show m₁ f=(fun x=>(∫ z,D f x z)+(∫ z,N f z x)+(∫ z,D f z x)) from rfl,
    Hessian.avg_add hv (d.row.add (n.comp measurable_swap).row).int (d.comp measurable_swap).row.int,
    Hessian.avg_add hv d.row.int (n.comp measurable_swap).row.int]
  rfl

#print axioms take₁_avg
#print axioms take₂_avg

end Colouring.Continuum.Residual.Arms.Lift
