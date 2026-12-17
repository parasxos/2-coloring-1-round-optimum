module

public import StrictLiftState

@[expose] public section


/-! W11–W18. An initial endpoint kills both separated and exterior terms in a low ordered pair. -/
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

open WeightedLayer (selected Pinned)
open Hessian (W W_false W_true)
variable (d:State f r)
include d
theorem State.pinned_last :
    ∀ᵐ v:T,v.2.2<r → (f v=true ↔ D f v.1 v.2.1=1) :=
  reverse_outer.quasiMeasurePreserving.ae d.flip.pinned

theorem State.in_price :
    ∀ᵐ p:Pair,p.2<r →
      N f p.1 p.2=Action.row (selected (flipOuter f)) p.1 ∧
      (∫ x,bits f (x,p)*N f x p.1)=0 := by
  filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae d.flip.rows,
    ae_before d.pinned_last,measurePreserving_fst.quasiMeasurePreserving.ae
      (ae_fwd d.flip.none_left)] with p hr hp hn hy
  refine ⟨hr hy,integral_eq_zero_of_ae ?_⟩
  filter_upwards [hp,hn] with z hz ht
  by_cases hh:f (z,p)=true
  · rw [show N f z p.1=0 from ht ((hz hy).mp hh),mul_zero];rfl
  change W f z p.1 p.2*_=(0:ℝ)
  rw [W_false hh,zero_mul]

theorem State.separated_zero :
    ∀ᵐ p:Pair,p.1<lowerCut (flipOuter f) → p.2<r → separated f r p=0 := by
  filter_upwards [center_fiber d.pinned_last,
    measurePreserving_fst.quasiMeasurePreserving.ae (ae_rev d.flip.active)] with p hp ht hx hy
  apply integral_eq_zero_of_ae
  filter_upwards [hp,ht] with z hz hh
  have he:f (p.1,z,p.2)≠true:=fun h=>hx.not_gt (hh ((hz hy).mp h)).2
  rw [W_false he,zero_mul];rfl

theorem State.outer_zero :
    ∀ᵐ p:Pair,p.2<r → Hessian.outer f p.1 p.2=0 := by
  have hh : ∀ᵐ y:I,∀ᵐ z:Pair,y<r→ f (z.1,z.2,y)=true → D f z.1 z.2=1 := by
    have hu:=d.flip.pinned
    rw [Measure.volume_eq_prod (α:=I) (β:=Pair)] at hu
    filter_upwards [Measure.ae_ae_of_ae_prod hu] with y hy
    filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae hy] with z hz h' h
    exact (hz h').mp h
  filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hh,
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (1:I))] with p hp ht hy
  apply integral_eq_zero_of_ae
  filter_upwards [hp,Measure.measurePreserving_swap.quasiMeasurePreserving.ae d.flip.none_left] with z hz hh
  by_cases h':f (z.1,z.2,p.2)=true
  · have hn:N f z.1 z.2=0:=hh (hz hy h')
    have hf:f (p.1,z.1,z.2)≠true:=fun h=>out_positive_of_bit (flipOuter_alt d.alt)
      (x:=z.2) (y:=z.1) (lt_of_le_of_ne p.1.2.2 ht) h hn
    rw [W_false hf,zero_mul];rfl
  rw [W_false h',mul_zero];rfl

#print axioms State.in_price
#print axioms State.separated_zero
#print axioms State.outer_zero

end Colouring.Continuum.Residual.Arms.Lift
