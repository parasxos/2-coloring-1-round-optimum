module

public import StrictLiftMove

@[expose] public section


/-! W11–W18. The diagonal estimate is bilinear in the two averaged upper rises. -/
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

def lowerTrial (f:Rule) (r:I) (F:I→ℝ) (p:Pair) :=
    (1-(r:ℝ))^2 -
      (t f-r+WeightedLayer.rise (flipOuter f) p.1)*(q f-r+WeightedLayer.rise f p.2) + F p.1

lemma mat_sub {U:Pair→ℝ} (hn:Bounded ν) (ht:Bounded θ) (hV:Bounded V) (hU:Bounded U) :
    matrix (fun p=>V p-U p) ν θ=matrix V ν θ-matrix U ν θ := by
  rw [matrix,matrix,matrix,←integral_sub (matrix_int hV hn ht) (matrix_int hU hn ht)]
  simp only [mul_sub]

lemma avg_above (hr:Law S ρ) (ha:Alternating f) (x:ℝ) :
    Hessian.avg ρ (fun y=>x+WeightedLayer.rise f y)=x+shift f ρ := by
  rw [Hessian.avg_add hr.bd (integrable_const _) (rise_bd ha).int,Hessian.avg_const,hr.total,one_mul];rfl

lemma low_estimate (d:State f r) (hc:Cap (flipOuter f) r) (hr:Law S ρ) (hs:S⊆lens f)
    (hF:Bounded F) (hp:∀ᵐ p:Pair,p.1∈S→p.2∈S→lowerTrial f r F p≤WeightedLayer.pairValue f r p) :
    lowValue f r-tax f r ρ-shift (flipOuter f) ρ*shift f ρ+Hessian.avg ρ F≤ matrix (kernel f r) ρ ρ := by
  have hn:Bounded (fun _:Pair=>(1-(r:ℝ))^2):=Bounded.const _
  have he := ((Bounded.const (t f-r)).add (rise_bd d.flip.alt)).comp (measurable_fst (β:=I))
  have hg := ((Bounded.const (q f-r)).add (rise_bd d.alt)).comp (measurable_snd (α:=I))
  have hl := hF.comp (measurable_fst (β:=I))
  have hv : Bounded (lowerTrial f r F) := (hn.sub (he.mul hg)).add hl
  have hh:matrix (lowerTrial f r F) ρ ρ ≤ matrix (kernel f r) ρ ρ := by
    apply hr.compare hr hv.int (kernel_bd d.meas r).int
    filter_upwards [hp,d.low_bound hc.bound] with p h₁ h₂ hx hy
    exact (h₁ hx hy).trans (h₂ (hs hx).2 (hs hy).1)
  unfold lowerTrial at hh
  erw [mat_add hr.bd hr.bd (hn.sub (he.mul hg)) hl,
    mat_sub hr.bd hr.bd hn (he.mul hg),mat_const hr hr,mat_left hr ρ F,
    mat_product ρ (fun x=>t f-r+WeightedLayer.rise (flipOuter f) x)
      (fun x=>q f-r+WeightedLayer.rise f x),
    avg_above hr d.flip.alt,avg_above hr d.alt] at hh
  unfold lowValue tax
  linarith only [hh]

lemma plain_estimate (d:State f r) (o:WeightedLayer.Stable f r) (hc:Cap (flipOuter f) r)
    (hr:Law S ρ) (hs:S⊆lens f) :
    lowValue f r-tax f r ρ-shift (flipOuter f) ρ*shift f ρ≤ matrix (kernel f r) ρ ρ := by
  have he:=low_estimate d hc hr hs (Bounded.const 0) (by
    filter_upwards [diagonal_plain d o] with p hp hx hy
    rw [lowerTrial,add_zero]
    exact hp (hs hx).2 (hs hy).1)
  rwa [Hessian.avg_const,mul_zero,add_zero] at he

#print axioms low_estimate
#print axioms plain_estimate

end Colouring.Continuum.Residual.Arms.Lift
