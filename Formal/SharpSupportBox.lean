module

public import SharpEulerBox

@[expose] public section


/-! W02 and W04. Each box specifies which of the four sufficient
tests to evaluate. The two support stages have distinct exclusions.
All divisions must have strictly positive denominators. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

def overHi (a:Box) : Box := ⟨a.hi+1,a.hi+1,a.ok⟩
def beats (jm j C L r:Box) : Bool :=
  ((jm-L/overHi r).top 0).sq.below (4*j*C)
def δBox (z h j:Box) :=
  4*Euler.qBox-1/6+h.cube/12-h/4+z*(h.sq/4-h/8+245/1000-5/16)+
    z.sq*(3*h/16+245/1000-23/64)+29*z.cube/192+(h+z)*(j-(1-h)/2).sq
def rBox (z h j:Box) :=
  let c := h+z
  let b := j+h+z
  let v := 1-z-j
  let R := ((c*v-h*b).top (c*(v+c.top (2*z)-b))).top 0/b
  let F := (j.sq+c*(2*z-h)).top 0/b
  R.top (F*z/(2*h+z))
def rNext (z h j:Box) := (z*(1-z-j)/(j+z)-h).top 0

def firstBox (z h j C jm:Box) :=
  let b := j+h+z
  let c := h+z
  let m := 1-2*h-z-j
  let P := C/j
  let B := (m.sq/4-P).top 0
  (2*c).below b && beats jm j C (j*(h*j-z.sq)) z &&
    beats jm j C (4*h*j*(P-z.sq)) ((B+z.sq-P).top 0) &&
    (z*j*(1-b).sq).below (4*c*C)

def lastBox (z h j C jm:Box) :=
  let b := j+h+z
  let c := h+z
  let m := 1-2*h-z-j
  let P := C/j
  let B := (m.sq/4-P).top 0
  let l := 180/1000-h
  let u := 480/1000-h
  let den := h*z+c*l
  let slope := h.sq*z*(2*h+z)/(den*(h*z+c*u))
  let d := h.sq*(l-z)/den-slope*l
  z.below (77/1000) && ((78/1000:Box).below h) &&
    ((340/1000:Box).below b) && b.below (600/1000) &&
    B.below (40/1000) && beats jm j C (50/1000) 1 &&
    (2*l).below m && m.below (2*u) && (l*(m-l)).below P && (u*(m-u)).below P &&
    (z*(1-z)).below (l*(1-m)+P) &&
    ((m-d).top 0).sq.below (4*(1+slope)*P)

inductive Stage where
  | infeasible
  | early
  | later
  | final

def test (z h j:Box) (stage:Stage) : Bool :=
  let M := 1-2*h-z
  let m := M-j
  let jm := (j*m).cap (M.sq/4-(j-M/2).sq)
  let C := Euler.cBox z h (160/1000)
  match stage with
  | .infeasible => Euler.reject z h (160/1000) j
  | .early => beats jm j C (δBox z h j) (rBox z h j)
  | .later => firstBox z h j C jm && beats jm j C (δBox z h j) (rNext z h j)
  | .final => firstBox z h j C jm && lastBox z h j C jm

inductive Split where
  | leaf (a:Stage)
  | x (l r : Split)
  | y (l r : Split)
  | w (l r : Split)
def verify (z h j:Box) : Split → Bool
  | .leaf s => test z h j s
  | .x a b => verify (BoxLo z) h j a && verify (BoxHi z) h j b
  | .y a b => verify z (BoxLo h) j a && verify z (BoxHi h) j b
  | .w a b => verify z h (BoxLo j) a && verify z h (BoxHi j) b

def Covered (z h j:Box) : Prop := ∃ c : Split, verify z h j c = true
variable {z h j : Box}
theorem joinX (a : Covered (BoxLo z) h j) (b : Covered (BoxHi z) h j) :
    Covered z h j := by
  obtain ⟨l,hl⟩ := a
  obtain ⟨r,hr⟩ := b
  exact ⟨.x l r,Bool.and_eq_true_iff.mpr ⟨hl,hr⟩⟩
theorem joinY (a : Covered z (BoxLo h) j) (b : Covered z (BoxHi h) j) :
    Covered z h j := by
  obtain ⟨l,hl⟩ := a
  obtain ⟨r,hr⟩ := b
  exact ⟨.y l r,Bool.and_eq_true_iff.mpr ⟨hl,hr⟩⟩
theorem joinW (a : Covered z h (BoxLo j)) (b : Covered z h (BoxHi j)) :
    Covered z h j := by
  obtain ⟨l,hl⟩ := a
  obtain ⟨r,hr⟩ := b
  exact ⟨.w l r,Bool.and_eq_true_iff.mpr ⟨hl,hr⟩⟩

end Colouring.Continuum.Residual.Support
