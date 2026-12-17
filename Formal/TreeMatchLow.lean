module

public import TreeMatchHighCost

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Insert
open ZPlateau Strip
open Hessian (W N W_true W_false)
open Collapse (Bounded bbits)
variable {f:Rule} {μ:Measure I} [IsFiniteMeasure μ] {x y z:I} {A K L D m d t:ℝ} {X:Set I} {H:Set Pair}


/-! Low extension of the complement. All labels in the new lower
class are interchangeable, so a single atom suffices. -/
def low (f:Rule) (X:Set I) (H:Set Pair) (z:I) : Rule:=fun p=>
  if p.2.1=z then
    if p.1=z then (if p.2.2=z ∨ p.2.2∈X then false else true) else true
  else if p.2.2=z then false else if p.1=z then
    (if p.2∈H then true else false) else !(f p)

lemma low_start (hx:x≠z) (hy:y≠z) : W (low f X H z) z x y=flag H (x,y) := by
  by_cases h:(x,y)∈H
  · rw [flag_mem h];exact W_true (by simp [low,hx,hy,h])
  rw [flag_off h];exact W_false (by simp [low,hx,hy,h])

lemma low_end (hx:x≠z) : W (low f X H z) z z x=1-flag X x := by
  by_cases h:x∈X
  · rw [flag_mem h,sub_self];exact W_false (by simp [low,h])
  rw [flag_off h,sub_zero];exact W_true (by simp [low,hx,h])

lemma low_middle (hx:x≠z) (hy:y≠z) {i:I} (hi:i≠z) :
    W (low f X H z) i x y=1-W f i x y := by
  cases h:f (i,x,y) <;> simp [W,bits,event,indicator,low,hx,hy,hi,h]

namespace Core
variable (a:Core μ f X H L D A)
include a
lemma low_meas (z:I) : Measurable (low f X H z) :=
  Measurable.ite (measurableSet_eq_fun measurable_snd.fst measurable_const)
    (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      (Measurable.ite ((measurableSet_eq_fun measurable_snd.snd measurable_const).union
        (a.xmeas.preimage measurable_snd.snd)) measurable_const measurable_const)
      measurable_const)
    (Measurable.ite (measurableSet_eq_fun measurable_snd.snd measurable_const)
      measurable_const (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
        (Measurable.ite (a.hmeas.preimage measurable_snd) measurable_const measurable_const)
        (Step.rev_meas a.meas)))

variable (he:∀ᵐ x ∂μ,x≠z) (hd:0≤d)
include he hd

lemma low_old (hx:x≠z) (hy:y≠z) :
    inc (add μ z d) (low f X H z) (x,y)=L-inc μ f (x,y)+d*flag H (x,y) ∧
    out (add μ z d) (low f X H z) (x,y)=L-out μ f (x,y) := by
  have hn:W (low f X H z) x y z=0:=W_false (by simp [low,hy])
  rw [inc_add (a.low_meas z) μ z hd,out_add (a.low_meas z) μ z hd]
  simp only [low_start hx hy,hn,mul_zero,add_zero]
  have hc : L=∫ _ ,(1:ℝ) ∂μ:=by rw [integral_const,smul_eq_mul,mul_one,a.size]
  have hi : Bounded (fun i:I=>W f i x y):=(bbits a.meas).comp (measurable_id.prodMk measurable_const)
  have ho : Bounded (fun i:I=>W f x y i):=
    (bbits a.meas).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  constructor
  · apply congrArg (·+d*flag H (x,y))
    rw [hc,inc,inc,←integral_sub (integrable_const _) (integ hi μ)]
    exact integral_congr_ae (he.mono fun _ h=>low_middle hx hy h)
  rw [hc,out,out,←integral_sub (integrable_const _) (integ ho μ)]
  exact integral_congr_ae (he.mono fun _ h=>low_middle hy h hx)

lemma low_next (hx:x≠z) : inc (add μ z d) (low f X H z) (x,z)=0 := by
  rw [inc_add (a.low_meas z) μ z hd]
  have hn (i:I) : W (low f X H z) i x z=0:=W_false (by simp [low,hx])
  unfold inc
  simp only [hn,mul_zero,add_zero,integral_zero]

lemma low_prev (hx:x≠z) :
    inc (add μ z d) (low f X H z) (z,x)=L+d*(1-flag X x) ∧
    out (add μ z d) (low f X H z) (z,x)=rowH μ H x := by
  have hn:W (low f X H z) z x z=0:=W_false (by simp [low,hx])
  rw [inc_add (a.low_meas z) μ z hd,out_add (a.low_meas z) μ z hd]
  simp only [low_end hx,hn,mul_zero,add_zero]
  constructor
  · apply congrArg (·+d*(1-flag X x))
    rw [←a.size,←mul_one (μ.real _),←smul_eq_mul,←integral_const]
    apply integral_congr_ae
    filter_upwards [he] with i hi
    exact W_true (by simp [low,hi])
  exact integral_congr_ae (he.mono fun _ hi=>low_start hx hi)

lemma low_same :
    inc (add μ z d) (low f X H z) (z,z)=L ∧
    out (add μ z d) (low f X H z) (z,z)=L-D := by
  have hn:W (low f X H z) z z z=0:=W_false (by simp [low])
  rw [inc_add (a.low_meas z) μ z hd,out_add (a.low_meas z) μ z hd]
  simp only [hn,mul_zero,add_zero]
  have hc : L=∫ _ ,(1:ℝ) ∂μ:=by rw [integral_const,smul_eq_mul,mul_one,a.size]
  constructor
  · rw [hc]
    apply integral_congr_ae
    filter_upwards [he] with i hi
    exact W_true (by simp [low,hi])
  rw [hc,←a.x_int,←integral_sub (integrable_const _) (integ (flag_bd a.xmeas) μ)]
  exact integral_congr_ae (he.mono fun _ hi=>low_end hi)

end Core
#print axioms Core.low_old
#print axioms Core.low_same

end Colouring.Continuum.Residual.Arms.Insert

