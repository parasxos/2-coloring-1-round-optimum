module

public import SharpSpikeFine
public import SharpCoverage

@[expose] public section


/-! A05. A closed two-dimensional cover. At every refinement the
same real D, b and R remain enclosed. A nonpositive lower bound for
a denominator is never used to reject a box. -/

namespace Colouring.Sharp.SpikeCheck
open Colouring.Dyadic Box

def rank : Box := Box.span (37230/100000) (37269/100000)
def startT : Box := Box.span (1/3) (37269/100000)
def startG : Box := Box.span 0 1

def F (t : Box) :=
  let v := rank - 1/3
  let x := t - 1/3
  2*(v.sq+v*x+x.sq)+v+x

def curv (t : Box) :=
  let k := 1-2*t
  let p : Box := 254/1000
  2*(1/4-(k+2*(256/1000))/4+(68/1000)*(k.sq+2*k*p+3*p.sq))

def den (t b u D R : Box) :=
  t.sq-((((t+b)*u-(t-b)*(4/10*t)).top 0)+(t+b)*D)*R

def cost (t q u D g j d A B : Box) :=
  (1+q/u+D/t)*A*B+(j*q.sq/u+q*D/t)*g*d*B+
  (q.sq/2+(1-2*t).sq/128+D.sq)*(g*d).sq+((g*(1-g)).cap (1/4))*d.sq*q*t

structure Ranges where
  D : Box
  b : Box
  R : Box
  deriving Repr

def init (t : Box) : Ranges :=
  ⟨(Box.span (3/1000) (2/100)).cap (2*(rank-t)),
    Box.span 0 ((1-t)*(8/1000)/(254/1000)),Box.span 0 (1/2)⟩

def uB (t D : Box) := (1-2*t-D).raise (254/1000)
def qB (t D : Box) := (t+D).cap (38/100)
def choice (g R : Box) := if R.below g then (0:Box) else Box.span 0 1

def tick (t g : Box) (a : Ranges) : Ranges :=
  let u := uB t a.D
  let q := qB t a.D
  let j := choice g a.R
  let R := a.R.cap (4*(3*(t+a.b)-1)*u*q*(1-g*(1-j))/(t-a.b).sq)
  let b := a.b.cap ((1-t)*R*a.D/u)
  let H := den t b u a.D R
  let D := if H.pos then a.D.cap ((F t/H)*(rank-t)) else a.D
  ⟨D,b,R⟩

def finalCheck (t g : Box) (a : Ranges) : Bool :=
  let u := uB t a.D
  let q := qB t a.D
  let j := choice g a.R
  let H := den t a.b u a.D a.R
  let d := Box.span 0 (F t/H)
  let A := Box.span 0 (F t/t)
  let B := Box.span 0 (t*d*a.R)
  a.D.empty || (H.pos && (cost t q u a.D g j d A B).below
    (curv t*((1-g*d).top 0).sq))

def iterate (t g : Box) : ℕ → Ranges
  | 0 => init t
  | n+1 => tick t g (iterate t g n)

def test (t g : Box) := finalCheck t g (iterate t g 5)

def check (t g : Box) : ℕ → Bool
  | 0 => test t g
  | n+1 => if test t g then true else
    if 25*(t.hi-t.lo)>g.hi-g.lo then
      check (Cover.BoxLo t) g n && check (Cover.BoxHi t) g n
    else check t (Cover.BoxLo g) n && check t (Cover.BoxHi g) n

end Colouring.Sharp.SpikeCheck
