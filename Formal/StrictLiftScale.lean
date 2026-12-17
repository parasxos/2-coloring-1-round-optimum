module

public import StrictLiftNull

@[expose] public section


/-! W11–W18. Both positive-part corrections transform with the square of the residual interval length. -/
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
open WeightedLayer (selected plateauLength plateauRank)
variable {ρ ν θ ω:I→ℝ} {S H:Set I} {V:Pair→ℝ} {F:I→ℝ} {A B C P τ ε η:ℝ}

lemma headroom (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    Strip.L g l*(1+(r:ℝ))=u g+2*height g l+Large.gap g := by
  rw [mul_add,mul_one,hr,height_id];unfold cRank;ring

include a b c in
lemma local_room (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    K₀ g l=Strip.L g l*(1+(r:ℝ)-q (residual g l)-t (residual g l)) := by
  rw [mul_sub,mul_sub,headroom hr,(Swap.cuts a b c (regime a b c)).1,
    (Swap.cuts a b c (regime a b c)).2]
  unfold K₀ Euler.rawK;ring

lemma outer_scale {u v K:ℝ} {Y:I→ℝ} (h:lowerCut g<σ l)
    (hi:Bounded F) (hr:Strip.L g l*(r:ℝ)=B) (ht:u=Strip.L g l*v)
    (he:∀ᵐ x:I,x<r→F (ι g l x)=Strip.L g l*Y x) :
    (∫ x in Arms.H g l B,max (u+F x-Strip.L g l*K) 0)=
    Strip.L g l^2*∫ x in Iio r,max (v+Y x-K) 0 := by
  have hp:0<Strip.L g l:=sub_pos.mpr h
  have hu:Bounded (fun x=>max (u+F x-Strip.L g l*K) 0):=
    (positive_bd ((((Bounded.const u).add hi).comp measurable_fst).sub
      (Bounded.const (Strip.L g l*K)))).comp (measurable_id.prodMk (show Measurable (fun _:I=>(0:I)) from measurable_const))
  have hx:(∫ x in Arms.H g l B,max (u+F x-Strip.L g l*K) 0)=
      (∫ x in J g l,(Arms.H g l B).indicator (fun z=>max (u+F z-Strip.L g l*K) 0) x) := by
    rw [setIntegral_indicator (H_meas ..),inter_eq_right.mpr (H_J ..)]
  rw [hx,ι_integral h (hu.indicator (H_meas ..)),sq,mul_assoc,
    ←integral_indicator measurableSet_Iio]
  congr 1
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ι_mem h,he] with x hx h'
  have hy:=ι_H h hr hx
  by_cases hh:x<r
  · rw [indicator_of_mem (hy.mpr hh),indicator_of_mem (show x∈Iio r from hh),
      h' hh,ht,←mul_add,←mul_sub,mul_max_of_nonneg _ _ hp.le,mul_zero]
  rw [indicator_of_notMem (mt hy.mp hh),indicator_of_notMem (show x∉Iio r from hh),mul_zero]

#print axioms outer_scale

end Colouring.Continuum.Residual.Arms.Lift
