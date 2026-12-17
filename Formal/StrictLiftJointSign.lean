module

public import StrictLiftActual

@[expose] public section


/-! W11–W18. For the combined perturbation only a negative low transfer is needed. -/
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

def LeftPrice (f:Rule) (r:I) :=
  q f-r+q f-plateauLength (flipOuter f)-2*WeightedLayer.total f/(1+(r:ℝ)-q f-t f)

def RightPrice (f:Rule) (r:I) (P:ℝ) :=
  t f-r+t f-P

set_option maxHeartbeats 600000 in
lemma joint_bound (d:State f r) (o:WeightedLayer.Stable f r) (hc:Cap f r)
    (hc':Cap (flipOuter f) r) (hk:0<1+(r:ℝ)-q f-t f)
    (h:Swap.Ready f r) (hg:Swap.ShortGap f r) (hw:∀ᵐ z:I,lowerCut f<z→tailWidth f z≤P)
    (ht:Law (terminal f) θ) (hr:Law (short f r) ρ) (hn:Law (Iio r) ν)
    (hη:0≤η) :
    nominal f r (plateauLength (flipOuter f)) 1+
      η*(LeftPrice f r*shift (flipOuter f) ρ+RightPrice f r P*shift f ρ)-
      η^2*(shift (flipOuter f) ρ*shift f ρ) ≤
      bill f r 2 (blend ν ρ θ (1+1-(-η)) (-η)) := by
  obtain ⟨hl,hu⟩:=short_lower d o hc' h hg hr
  have hb:=bonus_le d hc hc' hk hr (short_lens h)
  have he:=actual_high h d ht
  have hw':=mul_le_mul_of_nonneg_left (actual_cost h d hr ht hw) hη
  have hi:=mul_le_mul_of_nonneg_left hl (sq_nonneg η)
  have hv:=mul_le_mul_of_nonneg_left hb hη
  rw [bill_blend hn.bd hr.bd ht d.meas,low_pair d hc hn,mixed_pair d hr (short_lens h) hn,
    actual_base h d hn ht hw,hu]
  unfold nominal LeftPrice RightPrice
  unfold fixed at hw'
  rw [mul_div_assoc] 
  unfold tax at *
  linarith only [he,hi,hv,hw']

#print axioms joint_bound

end Colouring.Continuum.Residual.Arms.Lift
