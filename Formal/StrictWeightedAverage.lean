module

public import StrictWeightedPins

@[expose] public section


/-! W07. Evaluate the unnormalized insertion of an ordinary rank. -/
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

open Hessian (W N_bd D_bd)
theorem action_formula (hf:Measurable f) (τ:ℝ) (x:I) :
    Tree.actionScore τ f (Tree.actions f x) =
    ∫ v:Pair,W f x v.1 v.2*(τ-D f v.1 v.2)+
      W f v.1 x v.2*(τ-N f v.1 x-D f x v.2)+
      W f v.1 v.2 x*(τ-N f v.1 v.2) := by
  let L : Pair→ℝ := fun v=>W f x v.1 v.2
  let M : Pair→ℝ := fun v=>W f v.1 x v.2
  let R : Pair→ℝ := fun v=>W f v.1 v.2 x
  have hl : Bounded L := (Collapse.bbits hf).comp (measurable_const.prodMk measurable_id)
  have hc : Bounded M := (Collapse.bbits hf).comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hr : Bounded R := (Collapse.bbits hf).comp
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hn := N_bd hf
  have hd := D_bd hf
  have hi : Bounded (fun v:Pair=>N f v.1 x) := hn.comp (measurable_fst.prodMk measurable_const)
  have hj : Bounded (fun v:Pair=>D f x v.2) := hd.comp (measurable_const.prodMk measurable_snd)
  let k := Bounded.const (X:=Pair) τ
  have he := Action.action_formula hf τ (Tree.actions f x)
    ((event_meas hf).preimage (show Measurable (fun v:Pair=>(x,v)) from
      measurable_const.prodMk measurable_id))
    ((event_meas hf).preimage (show Measurable (fun v:Pair=>(v.1,x,v.2)) from
      measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
    ((event_meas hf).preimage (show Measurable (fun v:Pair=>(v.1,v.2,x)) from
      measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
    (fun _ _=>Iff.rfl) (fun _ _=>Iff.rfl) (fun _ _=>Iff.rfl)
  let u := hl.mul (k.sub hd)
  let v := hc.mul ((k.sub hi).sub hj)
  erw [integral_add (u.add v).int (hr.mul (k.sub hn)).int,integral_add u.int v.int]
  simp only [mul_sub]
  erw [integral_sub (hl.int.mul_const _) (hl.mul hd).int,
    integral_sub (((hc.int.mul_const _).sub (hc.mul hi).int)) (hc.mul hj).int,
    integral_sub (hc.int.mul_const _) (hc.mul hi).int,integral_sub (hr.int.mul_const _) (hr.mul hn).int]
  simp only [integral_mul_const]
  rw [he]
  change τ*(∫ v,L v) - (∫ v,L v*D f v.1 v.2) +
      (τ*(∫ v,R v) - (∫ v,R v*N f v.1 v.2)) +
      (τ*(∫ v,M v) - (∫ v,M v*D f x v.2) - (∫ v,M v*N f v.1 x)) = _
  unfold L M R
  ring

#print axioms action_formula


end Colouring.Continuum.Residual.Arms
