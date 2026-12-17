module

public import TreeWeightedMove

@[expose] public section


/-! W06. Two raw parent trials imply both insertion equations.
The constant parts of the parent score have been canceled. -/

open MeasureTheory Set Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Colouring.Tree
open Collapse (Bounded)

variable {f : Rule} {g : I → ℝ} {a z c τ : ℝ}

open Colouring.Weighted

def stripPart (d : Parent) (x : ℝ) :=
  (d.e-x)^2*(d.z/2-(d.e-x)/3) - (d.a+x)^3/3 +
  d.z*(d.a+x)^2/2 - d.z^2*(d.h+x)*(d.a+x) - d.z^3*x

def moveTrial (f : Rule) (r : I) (d : Parent) (x : ℝ) :=
  stripPart d x + moved f (1-(r:ℝ)) d.a d.z d.c r x

lemma strip_deriv (d : Parent) :
    HasDerivAt (stripPart d) (-d.S-d.a^2+d.z*d.a-d.z^2*(d.h+d.a)-d.z^3) 0 := by
  have he := hasDerivAt_id' (0:ℝ)
  have he₁ := he.const_sub d.e
  have he₂ := he.const_add d.a
  have hv := (((((he₁.pow 2).mul ((he₁.div_const 3).const_sub (d.z/2))).sub
    ((he₂.pow 3).div_const 3)).add (((he₂.pow 2).const_mul d.z).div_const 2)).sub
    ((((he.const_add d.h).const_mul (d.z^2)).mul he₂))).sub (he.const_mul (d.z^3))
  convert hv using 1
  · funext x; simp only [stripPart,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.pow_apply]
  simp only [Parent.S,Pi.pow_apply]
  ring

structure Raw (f : Rule) (r : I) (d : Parent) : Prop where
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
  centered : Fixed f (1-(r:ℝ)) d.a d.z d.c
  local_max : IsLocalMax (moveTrial f r d) 0
  count : d.m-d.z*d.U-d.z^2*d.β=d.adjustedMean
  euler : d.c*(d.U+2*d.z*d.β)=d.euler
  exchange : d.exchangeLength-2*d.exchangeGap≤0

variable {d : Parent} {r : I}

theorem Raw.transport (h : Raw f r d) : Transport f r d := by
  have he := h.centered.stationary h.meas h.apos
  refine ⟨h.meas,h.alt,h.response,h.pin,h.pin',h.apos,h.initial,h.small,h.short,h.norm,h.cut,
    h.mean,h.inward,h.outward,h.support,h.low,he,?_,h.count,h.euler,h.exchange⟩
  obtain ⟨t,ht⟩ := he
  have hc : 0<d.c := h.norm ▸ mul_pos h.apos (show 0<(r:ℝ) from h.initial)
  have hx := (strip_deriv d).add (moved_deriv h.meas ht hc h.norm)
  have hz := h.local_max.hasDerivAt_eq_zero hx
  have hv := lower_charge h.meas h.alt h.initial h.small h.low ht
  rw [Parent.transfer,Parent.v,h.cut,h.inward]
  linarith only [hz,hv]

theorem Raw.exact (h : Raw f r d) : d.a^3*excess f r=d.slack := h.transport.exact

#print axioms Raw.transport
#print axioms Raw.exact
end Colouring.Continuum.WeightedLayer
