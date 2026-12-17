module

public import StrictLiftCeiling

@[expose] public section


/-! W11–W18. An arbitrary signed combination of one initial, one common and one terminal law is admissible. -/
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

variable (d:State f r)
include d
lemma fee_right (hn:Law S ν) (hs:S⊆Iio (lowerCut f)) (hω:Law H ω) :
    matrix (Action.one (selected f)) ω ν=0 := by
  apply mat_fixed hω hn
  filter_upwards [d.active] with p hp _ hx
  exact indicator_of_notMem (fun h:p∈WeightedLayer.selected f=>(hp h).2.not_gt (hs hx)) (1:Pair→ℝ)

lemma fee_above (ht:Law H θ) (hi:Ceiling f H) :
    matrix (Action.one (selected f)) θ θ=0 := by
  apply mat_fixed ht ht
  filter_upwards [d.active] with p hp hx _
  exact indicator_of_notMem (fun h:p∈WeightedLayer.selected f=>(hp h).1.not_gt (hi.cut _ hx)) (1:Pair→ℝ)

lemma fee_across (hn:Law S ν) (hs:S⊆Iio (lowerCut f)) (ht:Law H θ) (hi:Ceiling f H) :
    matrix (Action.one (selected f)) ν θ=1 := by
  apply mat_fixed hn ht
  filter_upwards [d.nondegenerate,measurePreserving_fst.quasiMeasurePreserving.ae hi.top] with p hp hx hx' hy
  exact indicator_of_mem (show p∈WeightedLayer.selected f from hp.mpr ⟨hs hx',hx (hs hx') p.2 hy⟩) (1:Pair→ℝ)

lemma prepare (hn:Law (Iio r) ν) (hr:Law S ρ) (hs:S⊆Iio (lowerCut f))
    (ht:Law H θ) (hi:Ceiling f H) (τ η:ℝ) :
    Prepared f (blend ν ρ θ (τ+1-η) η) τ (η*Hessian.avg ρ (WeightedLayer.rise f)) := by
  have hn':Iio r⊆Iio (lowerCut f):=Iio_subset_Iio d.left.le
  refine ⟨blend_bd hn.bd hr.bd ht.bd _ _,?_,?_,?_,?_⟩
  · rw [int_blend hn.bd.int hr.bd.int ht.bd.int,hn.total,hr.total,ht.total];ring
  · have he : (Iio (lowerCut f)).indicator (blend ν ρ θ (τ+1-η) η)=
        blend ν ρ (fun _=>0) (τ+1-η) η:=by
      funext x
      by_cases h:x<lowerCut f
      · rw [indicator_of_mem (show x∈Iio _ from h),blend,blend,
          ht.supp x (fun y=>h.not_gt (hi.cut x y))]
      rw [indicator_of_notMem (show x∉Iio _ from h),blend,
        hn.supp x (fun y=>h (hn' y)),hr.supp x (fun y=>h (hs y))];ring
    rw [mass,←integral_indicator measurableSet_Iio,he,
      int_blend hn.bd.int hr.bd.int (integrable_const _) ,hn.total,hr.total,integral_zero];ring
  · rw [blend_avg hn.bd hr.bd ht.bd (prem_bd d),
      avg_prem_low d hn hn',avg_initial d hn,avg_prem_low d hr hs,avg_prem_high d ht hi]
    ring
  · rw [fee,blend_squared hn.bd hr.bd ht.bd (Bounded.one.indicator (WeightedLayer.selected_meas d.meas)),
      fee_right d hn hn' hn,fee_right d hr hs hr,fee_above d ht hi,
      fee_right d hn hn' hr,fee_right d hr hs hn,
      fee_across d hn hn' ht hi,fee_right d hn hn' ht,fee_across d hr hs ht hi,fee_right d hr hs ht]
    ring

#print axioms prepare

end Colouring.Continuum.Residual.Arms.Lift
