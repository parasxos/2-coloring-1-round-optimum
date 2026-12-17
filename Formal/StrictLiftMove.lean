module

public import StrictLiftPrepare
public import TreeGiftPlain

@[expose] public section


/-! W11–W18. Integrate the two placements with one endpoint in the initial interval. -/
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

def Cap (f:Rule) (r:I):Prop :=
  ∀ᵐ x:I,x<lowerCut f → WeightedLayer.rise f x≤1+(r:ℝ)-q f-t f

lemma Cap.bound (hc:Cap f r) :
    ∀ᵐ x:I,x<lowerCut f→(upperTrace f x:ℝ)≤1+(r:ℝ)-t f := by
  filter_upwards [hc] with x hx h'
  have hu:=hx h'
  unfold WeightedLayer.rise at hu
  linarith only [hu]

def shift (f:Rule) (ρ:I→ℝ) := Hessian.avg ρ (WeightedLayer.rise f)
def bonus (f:Rule) (r:I) (ρ:I→ℝ) := Hessian.avg ρ (gift f r)
def tax (f:Rule) (r:I) (ρ:I→ℝ) :=
  (q f-r)*shift (flipOuter f) ρ+(t f-r)*shift f ρ

lemma low_gift (d:State f r) (hc:Cap f r) :
    ∀ᵐ x:I,x<r→ gift f r x=0 := by
  filter_upwards [d.flip.low_rise] with x hx h'
  apply integral_eq_zero_of_ae
  rw [EventuallyEq,ae_restrict_iff' measurableSet_Iio]
  filter_upwards [hc] with z hz h
  rw [hx h',zero_add,max_eq_right (sub_nonpos.mpr (hz h))];rfl

lemma low_pair (d:State f r) (hc:Cap f r) (hn:Law (Iio r) ν) :
    matrix (kernel f r) ν ν=lowValue f r := by
  apply mat_fixed hn hn
  filter_upwards [d.mixed,measurePreserving_fst.quasiMeasurePreserving.ae d.flip.low_rise,
    measurePreserving_fst.quasiMeasurePreserving.ae (low_gift d hc)] with p hp hv hg hx hy
  rw [hp ((show p.1<r from hx).trans d.right) hy,hv hx,hg hx];ring

lemma mixed_pair (d:State f r) (hr:Law S ρ) (hs:S⊆lens f) (hn:Law (Iio r) ν) :
    matrix (fun p=>kernel f r p+kernel f r p.swap) ρ ν=
    2*lowValue f r-tax f r ρ+bonus f r ρ+bonus (flipOuter f) r ρ := by
  rw [mat_eq hr hn (F:=fun x=>2*lowValue f r-(q f-r)*WeightedLayer.rise (flipOuter f) x-
    (t f-r)*WeightedLayer.rise f x+gift f r x+gift (flipOuter f) r x)
    (by filter_upwards [d.ordered] with p hp hx hy; exact hp (hs hx).1 (hs hx).2 hy)]
  have he:=(rise_bd d.flip.alt).int.const_mul (q f-r)
  have hu:=(rise_bd d.alt).int.const_mul (t f-r)
  have hv:= (integrable_const (μ:=(volume:Measure I)) (2*lowValue f r)).sub he
  erw [Hessian.avg_add hr.bd ((hv.sub hu).add (gift_bd d.alt r).int) (gift_bd d.flip.alt r).int,
    Hessian.avg_add hr.bd (hv.sub hu) (gift_bd d.alt r).int,
    Hessian.avg_sub hr.bd hv hu,Hessian.avg_sub hr.bd (integrable_const _) he,
    Hessian.avg_const,hr.total,Hessian.avg_smul,Hessian.avg_smul]
  unfold tax shift bonus
  ring

lemma mat_product (ρ:I→ℝ) (F G:I→ℝ) :
    matrix (fun p=>F p.1*G p.2) ρ ρ=Hessian.avg ρ F*Hessian.avg ρ G := by
  rw [Hessian.avg,Hessian.avg,←integral_prod_mul (fun x=>ρ x*F x) (fun y=>ρ y*G y)]
  erw [matrix,Measure.volume_eq_prod]
  apply integral_congr_ae
  filter_upwards with p
  ring

#print axioms low_pair
#print axioms mixed_pair

end Colouring.Continuum.Residual.Arms.Lift
