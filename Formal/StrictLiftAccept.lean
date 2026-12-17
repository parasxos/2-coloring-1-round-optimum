module

public import StrictLiftTrial

@[expose] public section


/-! W11–W18. Every admissible bounded perturbation satisfies the transported quadratic test. -/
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

lemma scale_bill (g:Rule) (l:I) (f:Rule) (r:I) (v:I→ℝ) (hp:0<Strip.L g l) :
    Strip.L g l^4*bill f r (2/Strip.L g l) (shrink g l v)=Strip.L g l^2*bill f r 2 v := by
  have he:matrix (kernel f r) (shrink g l v) (shrink g l v)=matrix (kernel f r) v v/Strip.L g l^2 := by
    rw [matrix,matrix,←integral_div]
    exact integral_congr_ae (Eventually.of_forall fun _=>by unfold shrink;field_simp)
  have ht:Hessian.avg (shrink g l v) (Hessian.m₁ f)=Hessian.avg v (Hessian.m₁ f)/Strip.L g l := by
    rw [Hessian.avg,Hessian.avg,←integral_div]
    exact integral_congr_ae (Eventually.of_forall fun _=>by unfold shrink;ring)
  rw [bill,bill,he,ht]
  field_simp

variable {τ R:ℝ} (hd:Prepared (residual g l) v τ R)
include a b c hd
theorem test (hr:Strip.L g l*(r:ℝ)=cRank g l) (μ:ℝ) :
    let N:=1/u g
    let A:=Strip.L g l
    let z:=Large.gap g
    let e:=bCut f
    let Q:=Cubic.Q N (z/u g) (e/u g)
    A^2*bill (residual g l) r 2 v+
      cost N (u g) z A e (β g l) (U g l) Q τ μ 1 (A*R) ≤ 0 := by
  intro N A z e Q
  have hq:=(child_gap a c.blocks).1
  have hl:0<Strip.L g l:=sub_pos.mpr hq
  have hi:=patch_bd hd.bound g l τ μ
  have hs:=c.blocks.meas
  have ht:Tree.Best 1 (event h) := Split.best hs c.blocks.opt
  have hw:=ht.quadratic_nonpos (event_meas hs) (Hessian.dir hi)
  have he : (N*u g-u g-z)/2-(A-u g)=(l:ℝ) := by
    have hu:=upos a.term.sel
    rw [show N*u g=1 from one_div_mul_cancel hu.ne']
    unfold A Strip.L z Large.gap u
    rw [unitInterval.coe_symm_eq];ring
  have hx:=funext (trial a b c hd hr μ)
  rw [←quad_pay hs hi,hx,quad_add,quad_smul,
    quad_child (residual_meas hq a.flat.meas) (shrink_bd g l hd.bound),scale_bill _ _ _ _ _ hl] at hw
  unfold cost
  dsimp only
  rw [he]
  simpa only [one_mul,mul_one,rate,N,A,z,e,Q] using hw

#print axioms test

end Colouring.Continuum.Residual.Arms.Lift
