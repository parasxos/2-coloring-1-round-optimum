module

public import SharpCoverage

@[expose] public section


/-! W16. Original orientation. The top correction uses the amended
displacement estimate R3. We can drop the separate nonnegative
correction after R3 by using a further supporting plane for the budget. -/
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

def center (k:Box) := 1/8-(k-1/2).sq/2
def heightBox (k z:Box) :=
  let s:Box:=(1-k)/2
  let L:=104/1000+15/100*z
  Box.span L ((1266/10000 : Box).bot (center k+72/1000*z.sq/(L+s)))
def firstBox (k d z:Box) := (((1-k)-(d+z))/2).raise (144/1000)
def leftBox (k d z:Box) := (((1-k)-(d-z))/2).raise (155/1000)
def rightBox (k d z:Box) := (((1-k)+(d-z))/2).raise (225/1000)
def budgetBox (d z f:Box) :=
  Box.span 0 ((624/100000-27/1000*d).bot (4842/100000*f-742/100000+635/100000*z))
def polyBox (k d:Box) :=
  let x:=k-4/10
  95712/1000000-14088/100000*x+x.sq*(6192/10000-918/1000*x-73/100*x.sq)+
    d*(41/100*x.sq+118/1000*x-5184/10000+15/100*d)
def test (k d z:Box) : Bool :=
  let s:Box:=(1-k)/2
  let H:=heightBox k z
  let f:=firstBox k d z
  let i:=leftBox k d z
  let j:=rightBox k d z
  let W:=budgetBox d z f
  let c:=(H+z/2).cap (161/1000)
  let h:=(H-z/2).cap (125/1000)
  let X:=1-k+h
  let Y:=i+4/10*c
  let B:=Box.span 0 ((11/1000:Box).bot (W/j))
  let t:=(378/100-242/100*k+82/100*d+292/100*(H+center k))/(H+s)
  let w:=(k-2*H)*(d-z).sq/4-72/1000*z.sq
  let tilt:=(1/2-H/2+z/4-j).top 0
  let vA:=24/10+2*Y/k+(1+Y/k)*(c+7/100+(B+z*c)/f)/j-864/100*c
  let vB:=2+Y/k+X/f
  let fee:=325/100000/k
  let ea:=(vA-t*(i-fee)).top 0
  let eb:=(vB-t*(j-fee)).top 0
  let cost:=(13/1000*(ea.top eb)).bot (W*((ea/(i-fee)).top (eb/(j-fee))))
  let linear:=784/1000+94/100*H-69/100*k-1/100*d-19/10*z-X*c/f+144/100*(22/100)
  let gain:=polyBox k d+z*linear+t*w+144/100*(29/100000+6*c*tilt.sq)
  f.empty || i.empty || j.empty || H.empty || W.empty || cost.below gain
inductive Split where
  | leaf
  | x (l r : Split)
  | y (l r : Split)
  | w (l r : Split)
def verify (z h j:Box) : Split → Bool
  | .leaf => test z h j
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

end Colouring.Continuum.Residual.Localize.Joint
