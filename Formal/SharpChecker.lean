module

public import SharpTrialBox
public import TreeBox

@[expose] public section


/-! The finite checker. A leaf specifies an optional gap numerator
over 1000, the positive trial multiplier and the number of absorption
steps. Coverage uses closed bisections. -/

namespace Colouring.Sharp.Cover
open Colouring.Dyadic

def steps (a : FirstData) (w D d X R Λ U : Box) : Nat → Bool
  | 0 => false
  | n+1 =>
    let v := theta a.K d D a.C a.Cp R a.E a.h a.B a.c U
    let Z := bound a.K d v
    let U' := U.cap (Z*D.sq)
    v.below 1 && (U'.empty ||
      (if n = 0 then (margin w D a.τ d a.q a.t a.c a.h X a.γ R Z Λ).pos
       else steps a w D d X R Λ U' n))

def close (a : FirstData) (w D d s j : Box) (n : ℕ) : Bool :=
  let X := a.E.bot (a.u*D)
  let ε := X/(a.K*s)
  let L := 1+a.t/a.K
  let g := gain a.t j L a.E a.K ε d D a.γ a.τ a.q X
  s.pos && j.pos && (gap d a.h a.q a.B a.c s D).pos && ε.below L && g.pos &&
    steps a w D d X (1/g) (loss L ε) a.T n

def test (w D d : Box) (s j n : ℕ) : Bool :=
  let a := First w D d
  if s = 0 then a.reject else
    a.ready && close a w D d (Box.point s/1000) (Box.point j) n

def BoxLo (b : Box) : Box := ⟨b.lo,(b.lo+b.hi)/2,b.ok⟩
def BoxHi (b : Box) : Box := ⟨(b.lo+b.hi)/2,b.hi,b.ok⟩

inductive Cut where
  | leaf (s j n : ℕ)
  | x (l r : Cut)
  | y (l r : Cut)
  | z (l r : Cut)

def verify (w D d : Box) : Cut → Bool
  | .leaf s j n => test w D d s j n
  | .x l r => verify (BoxLo w) D d l && verify (BoxHi w) D d r
  | .y l r => verify w (BoxLo D) d l && verify w (BoxHi D) d r
  | .z l r => verify w D (BoxLo d) l && verify w D (BoxHi d) r

def startW : Box := Box.span (242/1000) (426/1000)
def startD : Box := Box.span 0 (276/1000)
def startd : Box := Box.span (875/10000) (1/9)

end Colouring.Sharp.Cover
