module

public import TreeWeightedPins
public import TreeWeightedSlack

@[expose] public section


/-! W06 and W15. Link the normalized action scores to the actual
length-unit slack. The transported-law and strip derivatives, the
mean count and Euler identity remain explicit parent obligations. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Colouring.Weighted

variable {f : Rule} {c L M : I} {P : ℝ}

open Colouring.Tree

structure Transport (f : Rule) (r : I) (d : Parent) : Prop where
  meas : Measurable f
  alt : Alternating f
  response : OneAtTies (1-(r:ℝ)) f
  pin : Pinned f r
  pin' : Pinned (flipOuter f) r
  apos : 0 < d.a
  initial : 0 < r
  small : r ≤ lowerCut f
  short : lowerCut f < 1
  norm : d.a*(r:ℝ)=d.c
  cut : d.β=d.a*q f
  mean : d.m=d.a^3*Tree.M (event f)
  inward : d.U=d.a^2*volume.real (selected f)
  outward : d.W=d.a^2*volume.real (selected (flipOuter f))
  support : ∀ᵐ i, i<lowerCut f → 0<Action.row (selected f) i
  low : ∀ᵐ i, i<r → Action.row (selected f) i = 1-q f ∧ Action.col (selected f) i = 0
  centered : ∃ t, Stationary f (1-(r:ℝ)) d.a d.z d.c t
  move : d.transfer (d.a^3*actionScore (1-(r:ℝ)) f (Tree.bottom f)) = 0
  count : d.m-d.z*d.U-d.z^2*d.β=d.adjustedMean
  euler : d.c*(d.U+2*d.z*d.β)=d.euler
  exchange : d.exchangeLength-2*d.exchangeGap≤0

namespace Transport
variable {d : Parent} (z : Transport f c d)
include z

lemma high :
    d.a^3*actionScore (1-(c:ℝ)) f (Tree.top f) =
    2*d.k*d.a^2-2*d.m+d.c*(d.U+d.W)+d.a^3*excess f c := by
  rw [top_charge z.meas z.alt z.response z.pin z.pin',z.mean,z.inward,z.outward,
    show d.k=d.a-d.c by rw [Parent.k,Parent.a,Parent.c];ring,
    ←z.norm]
  ring

lemma endpoints :
    d.a^3*actionScore (1-(c:ℝ)) f (Tree.top f)+d.z*d.c*d.β =
    d.a^3*actionScore (1-(c:ℝ)) f (Tree.bottom f)+d.z*d.c*d.v+d.z^2*d.c := by
  obtain ⟨t,ht⟩ := z.centered
  have he := (upper_charge z.meas z.alt z.support z.short ht).trans
    (lower_charge z.meas z.alt z.initial z.small z.low ht).symm
  rw [Parent.v,z.cut]
  linarith only [he]

theorem exact : d.a^3*excess f c = d.slack :=
  d.correction z.high z.endpoints z.move z.count z.euler

theorem nonneg : 0 ≤ d.a^3*excess f c :=
  d.sign z.high z.endpoints z.move z.count z.euler z.exchange

theorem terminal (h : TerminalData f c L M P) :
    ((data f c L M P).dilate d.a).Valid :=
  h.length_valid z.apos z.nonneg

theorem terminal_flip (h : TerminalData (flipOuter f) c L M P) :
    ((data (flipOuter f) c L M P).dilate d.a).Valid := by
  apply h.length_valid z.apos
  change 0 ≤ d.a^3*excess (flipOuter f) c
  rw [excess_flip z.alt]
  exact z.nonneg

#print axioms exact
#print axioms terminal
#print axioms terminal_flip
end Transport
end Colouring.Continuum.WeightedLayer
