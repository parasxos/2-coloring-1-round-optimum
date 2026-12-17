module

public import StrictLiftDelta

@[expose] public section


/-! W11–W18. Two transported charges of the selected incoming interface. -/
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
open WeightedLayer (selected selected_meas pair_slots)
def fee (f:Rule) (v:I→ℝ) := matrix (Action.one (selected f)) v v
def prem (f:Rule) (x:I) := Action.row (selected f) x+Action.col (selected f) x

lemma fee_shift (hf:Measurable f) (hv:Bounded v) (x:ℝ) :
    fee f (weight v x) = volume.real (selected f)+x*Hessian.avg v (prem f)+x^2*fee f v := by
  let G:=Action.one (selected f)
  have he:Bounded G:=Bounded.one.indicator (selected_meas hf)
  have hi:=((hv.comp (measurable_fst (β:=I))).add (hv.comp measurable_snd)).mul he
  have hj:=(pow2 hv).mul he
  have hu:(∫ p,G p)=volume.real (selected f):=integral_indicator_one (selected_meas hf)
  have hw:(∫ p:Pair,(v p.1+v p.2)*G p)=Hessian.avg v (prem f):=pair_slots hv (selected_meas hf)
  rw [←hu,←hw,fee,fee,matrix,matrix,←integral_const_mul,←integral_const_mul]
  erw [←integral_add he.int (hi.int.const_mul _),
    ←integral_add (he.int.add (hi.int.const_mul _)) (hj.int.const_mul _)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Pi.add_apply,power₂,weight,G];ring

variable {w:I→ℝ}
include a b c
theorem fee_convert (hv:Bounded v) (he:∀ᵐ z,v (ι g l z)=w z) :
    box v (J g l) (J g l) (incomingTrace g l) = Strip.L g l^2*fee (residual g l) w := by
  rw [box,ι_integral₂ (child_gap a c.blocks).1 ((pow2 hv).mul (incoming_bd a.flat.meas l))]
  congr 1
  apply integral_congr_ae
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae he,
    measurePreserving_snd.quasiMeasurePreserving.ae he,scaled_in a b c (regime a b c)]
    with p h₁ h₂ hi
  exact congrArg₂ (·*·) (congrArg₂ (·*·) h₁ h₂)
    (Swap.oneEq (l:=(ι₂ g l p).1) (r:=(ι₂ g l p).2) hi.2).symm

theorem limit_convert (hv:Bounded v) (he:∀ᵐ z,v (ι g l z)=w z) :
    mass v (leftSet g l) = Strip.L g l*mass w (Iio (lowerCut (residual g l))) := by
  have hq:=(child_gap a c.blocks).1
  have hk:= (Swap.cuts a b c (regime a b c)).1
  have hB : Bounded (Swap.bandBit g l) := Bounded.one.indicator (H_meas ..)
  rw [←band_weight,ι_integral hq (hv.mul hB),mass,←integral_indicator measurableSet_Iio]
  congr 1
  apply integral_congr_ae
  filter_upwards [he,ι_mem hq] with z hz hm
  have hh:=ι_H (r:=lowerCut (residual g l)) hq hk hm
  by_cases hn:z<lowerCut (residual g l)
  · rw [Swap.bandBit,indicator_of_mem (hh.mpr hn),Pi.one_apply,mul_one,hz,
      indicator_of_mem (show z∈Iio _ from hn)]
  rw [Swap.bandBit,indicator_of_notMem (mt hh.mp hn),mul_zero,indicator_of_notMem
    (show z∉Iio _ from hn)]

#print axioms fee_shift
#print axioms fee_convert
#print axioms limit_convert

end Colouring.Continuum.Residual.Arms.Lift
