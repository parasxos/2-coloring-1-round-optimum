module

public import StrictLiftTotal

@[expose] public section


/-! W11–W18. Ordered child kernel at its transported price. -/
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

open WeightedLayer (pairValue)
def separated (f:Rule) (r:I) (p:Pair) :=
  ∫ z, W f p.1 z p.2*(1-(r:ℝ)-N f p.1 z-D f z p.2)
def kernel (f:Rule) (r:I) (p:Pair) :=
  pairValue f r p+separated f r p-Hessian.outer f p.1 p.2
def bridge (f:Rule) (r:I) (p:Pair) :=
  kernel f r p+kernel f r p.swap+2*Hessian.m₁ f p.1
def self (f:Rule) (r:I) (p:Pair) := kernel f r p+2*Hessian.m₁ f p.1

def center (f:Rule) (p:Pair) := ∫ z, W f p.1 z p.2

lemma center_bd (hf:Measurable f) : Bounded (center f) :=
  ((Collapse.bbits hf).comp
    (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))).row

lemma sep_eq (hf:Measurable f) (r:I) (p:Pair) :
    separated f r p=Hessian.Z f p.1 p.2-(r:ℝ)*center f p := by
  have hw : Bounded (fun z=>W f p.1 z p.2) :=
    (Collapse.bbits hf).comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have hn : Bounded (fun z=>N f p.1 z) := (Hessian.N_bd hf).comp (measurable_const.prodMk measurable_id)
  have hd : Bounded (fun z=>D f z p.2) := (Hessian.D_bd hf).comp (measurable_id.prodMk measurable_const)
  rw [Hessian.Z,center,←integral_const_mul,
    ←integral_sub (hw.mul (((Bounded.const _).sub hn).sub hd)).int (hw.int.const_mul _)]
  exact integral_congr_ae (Eventually.of_forall fun _=>by ring)

lemma kernel_eq (hf:Measurable f) (r:I) (p:Pair) :
    kernel f r p=Hessian.F₂ f p.1 p.2-
      (r:ℝ)*(N f p.1 p.2+D f p.1 p.2+center f p) := by
  rw [kernel,sep_eq hf,Hessian.F₂,Hessian.K,pairValue]
  have hs : Hessian.charge (flipOuter f) p.2 p.1 =
      ∫ x,bits f (x,p)*(inDeg f (x,p.1):ℝ) := rfl
  rw [hs]
  unfold Hessian.charge N Hessian.D W
  simp only [Prod.mk.eta]
  ring

#print axioms kernel_eq

end Colouring.Continuum.Residual.Arms.Lift
