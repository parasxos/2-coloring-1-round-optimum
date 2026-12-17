module

public import SharpEulerData
public import SharpCoverage

@[expose] public section


/-! R11 and R12. Dyadic boxes for the uniform-denominator
one-quadratic test. A partition proves a fact about every real point
of its closed box, including each shared face. -/
namespace Colouring.Continuum.Residual.Euler

open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

def up (a:Box) : Box := ⟨a.hi,a.hi,a.ok⟩
def qBox : Box := 8*6019297417/1000000000000
def δBox (z h j:Box) :=
  4*qBox-1/6+h.cube/12-h/4+z*(h.sq/4-h/8+39/160-5/16)+
    z.sq*(3*h/16+39/160-1441/4000)+361*z.cube/2400+(h+z)*(j-(1-h)/2).sq
def cBox (z h s:Box) := h*(h+z)+s*z.sq
def rBox (z h j:Box) :=
  let b := j+h+z
  let v := 1-z-j
  ((0:Box).top (((h+z)*v-h*b).top ((h+z)*(v+2*z-b)))).top
    (4*z*(j.sq+(h+z)*(2*z-h)))
def reject (z h s j:Box) : Bool :=
  let b := j+h+z
  let M := 1-2*h-z
  let m := M-j
  let C := cBox z h s
  (b-2*z).negative || (m-z).negative || (M.cube-27*C).negative ||
    (j*m.sq-4*C).negative || ((2*z-m).pos && (j*z*(m-z)-C).negative)
def test (z h s j:Box) : Bool :=
  let b := j+h+z
  let M := 1-2*h-z
  let m := M-j
  let jm := (j*m).cap (M.sq/4-(j-M/2).sq)
  let C := cBox z h s
  let U := up (rBox z h j)
  let E := U*jm-δBox z h j*b
  reject z h s j || ((E.top 0).sq.below (4*U.sq*j*C))

inductive Split where
  | leaf
  | x (l r : Split)
  | y (l r : Split)
  | w (l r : Split)
def verify (z h s j:Box) : Split → Bool
  | .leaf => test z h s j
  | .x a b => verify (BoxLo z) h s j a && verify (BoxHi z) h s j b
  | .y a b => verify z (BoxLo h) s j a && verify z (BoxHi h) s j b
  | .w a b => verify z h s (BoxLo j) a && verify z h s (BoxHi j) b

def Covered (z h s j:Box) : Prop := ∃ c : Split, verify z h s j c = true

variable {z h s j : Box}
theorem joinX (a : Covered (BoxLo z) h s j) (b : Covered (BoxHi z) h s j) :
    Covered z h s j := by
  obtain ⟨l,hl⟩ := a
  obtain ⟨r,hr⟩ := b
  exact ⟨.x l r,Bool.and_eq_true_iff.mpr ⟨hl,hr⟩⟩

theorem joinY (a : Covered z (BoxLo h) s j) (b : Covered z (BoxHi h) s j) :
    Covered z h s j := by
  obtain ⟨l,hl⟩ := a
  obtain ⟨r,hr⟩ := b
  exact ⟨.y l r,Bool.and_eq_true_iff.mpr ⟨hl,hr⟩⟩

theorem joinW (a : Covered z h s (BoxLo j)) (b : Covered z h s (BoxHi j)) :
    Covered z h s j := by
  obtain ⟨l,hl⟩ := a
  obtain ⟨r,hr⟩ := b
  exact ⟨.w l r,Bool.and_eq_true_iff.mpr ⟨hl,hr⟩⟩

end Colouring.Continuum.Residual.Euler
