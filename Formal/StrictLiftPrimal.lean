module

public import StrictLiftSigned
public import SharpLiftCoefficients

@[expose] public section


/-! W11–W18. Raw endpoint prices from the exact parent polynomial and the nominal child counts. -/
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

def quota (f g:Rule) := Cubic.Q (1/u g) (Large.gap g/u g) (bCut f/u g)

def due (f g k:Rule) (l:I) (b:ℝ) :=
  topCost (1/u g) (u g) (Large.gap g) (Strip.L g l) (bCut f)
    (Strip.L g l*q k) (Strip.L g l*t k) (Strip.L g l*b)
    (Strip.L g l^2*WeightedLayer.total k) (quota f g)

def jointCost (f g k:Rule) (l:I) :=
  energy (1/u g) (u g) (Large.gap g) (Strip.L g l) (bCut f) (β g l)
    (Strip.L g l*q k) (Strip.L g l*t k) (Strip.L g l*plateauLength (flipOuter k))
    (A₀ g l) (Strip.L g l^2*WeightedLayer.total k) (Strip.L g l^2*WeightedLayer.total (flipOuter k))
    (quota f g)

set_option maxHeartbeats 600000 in
lemma hits_scale (k:Rule) (r:I) (A u z b τ:ℝ) (hr:A*(r:ℝ)=A-u+z) :
    A^2*nominal k r b τ=
      hits u z A (A*q k) (A*t k) (A*b) (A^2*WeightedLayer.total k)
        (A^2*WeightedLayer.total (flipOuter k)) τ := by
  unfold nominal lowValue HH mix hits
  dsimp only
  rw [←hr,show u-z=A*(1-(r:ℝ)) by linarith only [hr]]
  ring

lemma width_split (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    Strip.L g l*(r:ℝ)=Strip.L g l-u g+Large.gap g := by
  rw [hr,height_id];unfold cRank;ring

include a c
lemma slot_pos : 0<slot (1/u g) (u g) (Large.gap g) (Strip.L g l) := by
  have he:slot (1/u g) (u g) (Large.gap g) (Strip.L g l)=(l:ℝ):=by
    rw [slot,one_div_mul_cancel (upos a.term.sel).ne']
    unfold Strip.L Large.gap u
    rw [unitInterval.coe_symm_eq];ring
  exact he.trans_gt (strip_positive a c)

lemma price_top (hr:Strip.L g l*(r:ℝ)=cRank g l) (k:Rule) (x R:ℝ) :
    expense f g l 0 0 R + Strip.L g l^2*nominal k r x 0= -due f g k l x := by
  rw [hits_scale _ _ _ _ _ _ _ (width_split hr)]
  have he:U g l=β g l*(Strip.L g l-β g l)-A₀ g l:=by unfold U β;ring
  unfold expense
  rw [he]
  exact quad_top _ _ _ _ _ _ _ _ _ _ _ _ _ 1 _ (slot_pos a c)

lemma price_joint (hr:Strip.L g l*(r:ℝ)=cRank g l) (k:Rule) (R:ℝ) :
    expense f g l 1 (2/5) R+Strip.L g l^2*nominal k r (plateauLength (flipOuter k)) 1=
      -jointCost f g k l-(Large.gap g+2/5*(Strip.L g l-u g+Large.gap g))*(Strip.L g l*R) := by
  rw [hits_scale _ _ _ _ _ _ _ (width_split hr)]
  have he:U g l=β g l*(Strip.L g l-β g l)-A₀ g l:=by unfold U β;ring
  unfold expense
  rw [he]
  simpa only [one_mul,jointCost,quota] using quad_joint (1/u g) (u g) (Large.gap g) (Strip.L g l)
    (bCut f) (β g l) (Strip.L g l*q k) (Strip.L g l*t k) (Strip.L g l*plateauLength (flipOuter k))
    (A₀ g l) (Strip.L g l^2*WeightedLayer.total k) (Strip.L g l^2*WeightedLayer.total (flipOuter k))
    (quota f g) 1 (Strip.L g l*R) (slot_pos a c)

#print axioms price_top
#print axioms price_joint

end Colouring.Continuum.Residual.Arms.Lift
