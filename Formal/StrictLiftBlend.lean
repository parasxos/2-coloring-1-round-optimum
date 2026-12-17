module

public import StrictLiftPrices

@[expose] public section


/-! W11–W18. Arbitrary signed combinations of the three endpoint probability densities. -/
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

open Hessian (Law uniform)
open WeightedLayer (rise selected plateauLength plateauRank)
variable {ρ ν θ ω:I→ℝ} {S H:Set I} {V:Pair→ℝ} {F:I→ℝ} {A B C P τ ε η:ℝ}

def blend (ν ρ θ:I→ℝ) (A B:ℝ) (x:I):=A*ν x+B*ρ x+θ x

lemma blend_bd (hn:Bounded ν) (hr:Bounded ρ) (ht:Bounded θ) (A B:ℝ) :
    Bounded (blend ν ρ θ A B) :=
  (((Bounded.const A).mul hn).add ((Bounded.const B).mul hr)).add ht

lemma int_blend (hn:Integrable ν volume) (hr:Integrable ρ volume)
    (ht:Integrable θ volume) (A B:ℝ) :
    (∫ x,blend ν ρ θ A B x)=A*(∫ x,ν x)+B*(∫ x,ρ x)+(∫ x,θ x) := by
  erw [←integral_const_mul,←integral_const_mul,←integral_add (hn.const_mul _) (hr.const_mul _),
    ←integral_add ((hn.const_mul _).add (hr.const_mul _)) ht];rfl

lemma blend_avg (hn:Bounded ν) (hr:Bounded ρ) (ht:Bounded θ) (hF:Bounded F) (A B:ℝ) :
    Hessian.avg (blend ν ρ θ A B) F=A*Hessian.avg ν F+B*Hessian.avg ρ F+Hessian.avg θ F := by
  erw [Hessian.avg,Hessian.avg,Hessian.avg,Hessian.avg,←int_blend (hn.mul hF).int (hr.mul hF).int (ht.mul hF).int]
  apply integral_congr_ae
  filter_upwards with x
  simp only [blend,Pi.add_apply];ring

lemma matrix_int (hV:Bounded V) (hn:Bounded ν) (hr:Bounded ρ) :
    Integrable (fun p:Pair=>ν p.1*ρ p.2*V p) volume :=
  (((hn.comp measurable_fst).mul (hr.comp measurable_snd)).mul hV).int

lemma blend_left (hn:Bounded ν) (hr:Bounded ρ) (ht:Bounded θ) (hw:Bounded ω) (hV:Bounded V) (A B:ℝ) :
    matrix V (blend ν ρ θ A B) ω=A*matrix V ν ω+B*matrix V ρ ω+matrix V θ ω := by
  have he:=matrix_int hV hn hw
  have hu:=matrix_int hV hr hw
  erw [matrix,matrix,matrix,matrix,←integral_const_mul,←integral_const_mul,
    ←integral_add (he.const_mul _) (hu.const_mul _),
    ←integral_add ((he.const_mul _).add (hu.const_mul _)) (matrix_int hV ht hw)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [blend,Pi.add_apply];ring

lemma mat_swap (V:Pair→ℝ) (ν ρ:I→ℝ) :
    matrix V ν ρ=matrix (fun p=>V p.swap) ρ ν := by
  rw [matrix,matrix,Measure.volume_eq_prod,←integral_prod_swap]
  apply integral_congr_ae
  filter_upwards with p
  rw [mul_comm (ν p.swap.1)];rfl

lemma blend_right (hn:Bounded ν) (hr:Bounded ρ) (ht:Bounded θ) (hw:Bounded ω) (hV:Bounded V) (A B:ℝ) :
    matrix V ω (blend ν ρ θ A B)=A*matrix V ω ν+B*matrix V ω ρ+matrix V ω θ := by
  rw [mat_swap,blend_left hn hr ht hw (hV.comp measurable_swap),
    mat_swap V ω ν,mat_swap V ω ρ,mat_swap V ω θ]

lemma blend_squared (hn:Bounded ν) (hr:Bounded ρ) (ht:Bounded θ) (hV:Bounded V) (A B:ℝ) :
    matrix V (blend ν ρ θ A B) (blend ν ρ θ A B)=
    A^2*matrix V ν ν+B^2*matrix V ρ ρ+matrix V θ θ+
    A*B*(matrix V ρ ν+matrix V ν ρ)+
    A*(matrix V ν θ+matrix V θ ν)+B*(matrix V ρ θ+matrix V θ ρ) := by
  rw [blend_left hn hr ht (blend_bd hn hr ht A B) hV,blend_right hn hr ht hn hV,
    blend_right hn hr ht hr hV,blend_right hn hr ht ht hV]
  ring

#print axioms blend_squared

end Colouring.Continuum.Residual.Arms.Lift
