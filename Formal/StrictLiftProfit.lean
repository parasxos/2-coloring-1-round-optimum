module

public import StrictLiftDeviation

@[expose] public section


/-! W11–W18. A common two-sign estimate for an actual terminal class and its limiting substitute. -/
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

def nominal (f:Rule) (r:I) (b τ:ℝ) :=
  (τ+1)^2*lowValue f r+(τ+1)*mix f r+HH f r b

def profit (f:Rule) (r:I) (ρ:I→ℝ) (b η:ℝ) :=
  let Z:=bonus f r ρ+bonus (flipOuter f) r ρ
  η*(-(q f-b)*shift (flipOuter f) ρ-(t f+b)*shift f ρ+Z)-
    η^2*(shift (flipOuter f) ρ*shift f ρ+Z)

def spread (η:ℝ):=1+|1-η|+|η|

def Forcing (f:Rule) (r:I) (H:Set I) (b ε:ℝ) :=
  ∀ᵐ p:Pair,p.2∈H →
      (p.1∈H → HH f r b-ε≤ self f r p) ∧
      (p.1<lowerCut f → p.1<lowerCut (flipOuter f) →
        |bridge f r p-tip f ((r:ℝ)-b) ((r:ℝ)-(-b)) (mix f r) p.1|≤ε)

variable {b':ℝ}

lemma convex_price (d:State f r) (ht:Law H θ) (he:Forcing f r H b' ε)
    (hr:Law S ρ) (hs:S⊆lens f) (hn:Law (Iio r) ν) (η:ℝ) :
    HH f r b'+(1-η)*mix f r+η*fixed f r ρ b' (-b')-spread η*ε ≤
    matrix (self f r) θ θ+(1-η)*matrix (bridge f r) ν θ+η*matrix (bridge f r) ρ θ := by
  have hh:=mat_high d ht (A:=HH f r b'-ε) (by
    filter_upwards [he] with p hp hx hy
    exact (hp hy).1 hx)
  have h₁:=mat_close d hr ht (b:=b') (P:=-b') (ε:=ε) (by
    filter_upwards [he] with p hp hx hy
    exact (hp hy).2 (hs hx).1 (hs hx).2)
  have h₂:=mat_close d hn ht (b:=b') (P:=-b') (ε:=ε) (by
    filter_upwards [he] with p hp hx hy
    exact (hp hy).2 ((show p.1<r from hx).trans d.left) ((show p.1<r from hx).trans d.right))
  rw [fixed,shift,shift,avg_initial d hn,avg_initial d.flip hn,mul_zero,mul_zero,sub_zero,sub_zero] at h₂
  unfold spread
  linarith only [hh,perturb h₁ η,perturb h₂ (1-η)]

set_option maxHeartbeats 600000 in
lemma profit_bound (d:State f r) (o:WeightedLayer.Stable f r) (hc:Cap f r)
    (hc':Cap (flipOuter f) r) (ht:Law H θ) (he:Forcing f r H b' ε)
    (hr:Law S ρ) (hs:S⊆lens f) (hn:Law (Iio r) ν) (η:ℝ) :
    nominal f r b' 0+profit f r ρ b' η-spread η*ε ≤
      bill f r 2 (blend ν ρ θ (0+1-η) η) := by
  have hi:=convex_price d ht he hr hs hn η
  have hv:=mul_le_mul_of_nonneg_left (plain_estimate d o hc' hr hs) (sq_nonneg η)
  rw [bill_blend hn.bd hr.bd ht d.meas,low_pair d hc hn,mixed_pair d hr hs hn]
  unfold nominal profit
  dsimp only
  unfold fixed at hi
  unfold tax at *
  linarith only [hi,hv]

#print axioms profit_bound

end Colouring.Continuum.Residual.Arms.Lift
