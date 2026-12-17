module

public import TreeMatchHigh

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Insert
open ZPlateau Strip
open Hessian (W N W_true W_false)
open Collapse (Bounded bbits)
variable {f:Rule} {μ:Measure I} [IsFiniteMeasure μ] {x y z:I} {A K L D m d t:ℝ} {X:Set I} {H:Set Pair}

namespace Core
variable (a:Core μ f X H L D A) (he:∀ᵐ x ∂μ,x≠z) (hd:0≤d)
include a he hd


/-! Ordered pair table for a single new upper strip. -/

lemma high_old (hx:x≠z) (hy:y≠z) :
    inc (add μ z d) (high f X H z) (x,y)=inc μ f (x,y) ∧
    out (add μ z d) (high f X H z) (x,y)=out μ f (x,y)+d*flag H (x,y) := by
  have hn:W (high f X H z) z x y=0:=W_false (by simp [high,hy,hx])
  have hv:W (high f X H z) x y z=flag H (x,y):=
    (high_bit (f:=f) (X:=X) (z:=z) (H:=H) (x,y)).trans (eq_flag (by simp [freshH,hx,hy]))
  rw [inc_add (a.high_meas z) μ z hd,out_add (a.high_meas z) μ z hd]
  simp only [hn,hv,mul_zero,add_zero]
  constructor
  · apply integral_congr_ae
    filter_upwards [he] with i hi
    have hu:high f X H z (i,x,y)=f (i,x,y):=by simp [high,hy,hx,hi]
    cases hv':f (i,x,y) <;> simp [W,bits,event,indicator,hu,hv']
  apply congrArg (·+d*flag H (x,y))
  apply integral_congr_ae
  filter_upwards [he] with i hi
  have hu:high f X H z (x,y,i)=f (x,y,i):=by simp [high,hy,hx,hi]
  cases hv':f (x,y,i) <;> simp [W,bits,event,indicator,hu,hv']

lemma high_next (hx:x≠z) :
    inc (add μ z d) (high f X H z) (x,z)=colH μ H x ∧
    out (add μ z d) (high f X H z) (x,z)=L+d*flag X x := by
  have hn:W (high f X H z) z x z=0:=W_false (by simp [high,freshH])
  have hv:W (high f X H z) x z z=flag X x:=by
    rw [show W (high f X H z) x z z=flag (freshH X H z) (x,z) from high_bit (x,z)]
    simp [flag,indicator,freshH,hx]
  rw [inc_add (a.high_meas z) μ z hd,out_add (a.high_meas z) μ z hd]
  simp only [hn,hv,mul_zero,add_zero]
  constructor
  · apply integral_congr_ae
    filter_upwards [he] with i hi
    exact (high_bit (i,x)).trans (eq_flag (by simp [freshH,hx,hi]))
  apply congrArg (·+d*flag X x)
  rw [←a.size,←mul_one (μ.real _),←smul_eq_mul,←integral_const]
  apply integral_congr_ae
  filter_upwards [he] with i hi
  exact W_true (by simp [high,hi])

lemma high_prev (hx:x≠z) :
    inc (add μ z d) (high f X H z) (z,x)=L+d ∧
    out (add μ z d) (high f X H z) (z,x)=0 := by
  have hn:W (high f X H z) z z x=1:=W_true (by simp [high,hx])
  have hv:W (high f X H z) z x z=0:=W_false (by simp [high,freshH])
  rw [inc_add (a.high_meas z) μ z hd,out_add (a.high_meas z) μ z hd]
  simp only [hn,hv,mul_one,mul_zero,add_zero]
  constructor
  · apply congrArg (·+d)
    rw [←a.size,←mul_one (μ.real _),←smul_eq_mul,←integral_const]
    apply integral_congr_ae
    filter_upwards with i
    exact W_true (by simp [high,hx])
  apply integral_eq_zero_of_ae
  filter_upwards [he] with i hi
  exact W_false (by simp [high,hi,hx])

lemma high_same :
    inc (add μ z d) (high f X H z) (z,z)=D ∧
    out (add μ z d) (high f X H z) (z,z)=L := by
  have hn:W (high f X H z) z z z=0:=W_false (by simp [high,freshH])
  rw [inc_add (a.high_meas z) μ z hd,out_add (a.high_meas z) μ z hd]
  simp only [hn,mul_zero,add_zero]
  constructor
  · rw [←a.x_int]
    apply integral_congr_ae
    filter_upwards [he] with i hi
    rw [show W (high f X H z) i z z=flag (freshH X H z) (i,z) from high_bit (i,z)]
    simp [flag,indicator,freshH,hi]
  rw [←a.size,←mul_one (μ.real _),←smul_eq_mul,←integral_const]
  apply integral_congr_ae
  filter_upwards [he] with i hi
  exact W_true (by simp [high,hi])


end Core

#print axioms Core.high_same

end Colouring.Continuum.Residual.Arms.Insert

