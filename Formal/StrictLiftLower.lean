module

public import StrictLiftIntegral

@[expose] public section


/-! W11–W18. Delete the low class at arbitrary masses without appealing to a stationarity equation. -/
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

def floorScore (t z R:ℝ) :=
  t*(t+z)^2*R+t*(R-z)*(t+R)^2+t*R^3+t*(t+R)*z*(R-z)

variable (hv:Bounded v)
include hv
lemma split_box (hV:Bounded V) (hs:MeasurableSet S) (x:I) :
    box v S univ V=box v S (Iio x) V+box v S (Ioi x) V := by
  have he : S ×ˢ (univ:Set I)=ᵐ[volume] S ×ˢ (Iio x∪Ioi x) := by
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae (split_rank x)] with z hz
    exact and_congr Iff.rfl hz
  have hd : Disjoint (S ×ˢ Iio x) (S ×ˢ Ioi x) :=
    disjoint_left.mpr fun p h h' => lt_asymm (show p.2<x from h.2) h'.2
  rw [box,setIntegral_congr_set he,Set.prod_union,setIntegral_union hd (hs.prod measurableSet_Ioi)
    ((pow2 hv).mul hV).int.integrableOn ((pow2 hv).mul hV).int.integrableOn]
  rfl

include a b c
theorem head_integral :
    box v (low g) univ (charge v h) =
      mass v (low g)*mass v (head g)*(mass v (core g)*mass v (head g))+
      mass v (low g)*mass v (high g)*mass v univ^2 := by
  have he:=head_cost a b c hv
  rw [split_box hv (charge_bd hv c.blocks.meas) measurableSet_Iio (lowerCut g)]
  have hh : box v (low g) (head g) (charge v h)=
      box v (low g) (head g) (fun _=>mass v (core g)*mass v (head g)) :=
    box_congr v measurableSet_Iio measurableSet_Iio (he.mono fun _ hx h' => (hx h').1)
  have ht : box v (low g) (high g) (charge v h)=
      box v (low g) (high g) (fun _=>mass v univ^2) :=
    box_congr v measurableSet_Iio measurableSet_Ioi (he.mono fun _ hx h' => (hx h').2)
  rw [hh,ht,box_const,box_const]

theorem lower_identity :
    value v univ (bits h) (mass v univ) =
      floorScore (mass v (low g)) (mass v (Strip.band g)) (mass v (core g))+
      value v (core g) (missing h) (mass v (core g)-mass v (low g)) := by
  have he:=charge_bd hv c.blocks.meas
  have hu:=split_box hv he (show MeasurableSet (low g) from measurableSet_Iio) (small g)
  have hz : box v (core g) (low g) (charge v h)=box v (core g) (low g) (fun _=>0) :=
    box_congr v measurableSet_Ioi measurableSet_Iio (below_cost a b c v)
  have hd : Disjoint (low g) (core g) := disjoint_left.mpr fun y h h' => lt_asymm (show y<small g from h) h'
  rw [box_charge hv c.blocks.meas,box_parts hv he measurableSet_Iio measurableSet_Ioi hd
    (split_rank (small g)),←hu,hz,box_const,head_integral a b c hv,core_integral a b c hv,
    mass_cut hv a.term.sel,mass_rank hv (small g),core_mass hv a.term.sel,floorScore]
  ring

#print axioms lower_identity


end Colouring.Continuum.Residual.Arms.Lift
