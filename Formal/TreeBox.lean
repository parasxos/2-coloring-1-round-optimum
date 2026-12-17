module

public import SharpDyadicMul
public import SharpBad

@[expose] public section


/-! Initial interval pruning for the two finite trials. All rejection
conditions use comparison tests on dyadic intervals with validity bits. -/

namespace Colouring.Sharp

open Colouring.Dyadic

structure FirstData where
  reject : Bool
  ready : Bool
  q : Box
  t : Box
  u : Box
  K : Box
  τ : Box
  c : Box
  h : Box
  γ : Box
  E : Box
  B : Box
  T : Box
  C : Box
  Cp : Box
  deriving Repr

namespace FirstData

def floorG : Box := 6019297417/1000000000000

def gammaCap (d τ ch : Box) : Box :=
  let k := (2554:Box)/10000
  let g := (1+3*(k*(1-k).sq/4))/192
  (floorG.span (310405/50937984)).cap (g+d.sq*(ch+2*τ*d/3)/(8*τ.sq.sq))

def mBox (w D d u τ ch : Box) : Box :=
  let e := (u-d)*ch-d.sq*τ
  let f := w*((1/9-d)*(2-3*w)-2*(w-1/3).sq)-(u-d)*D.sq/4
  (e.cap f).raise 0

def chBox (w D d c h : Box) : Box :=
  (c*h).cap ((w-d).sq-D.sq/4)

def tighten (M K h E : Box) : Box := E.cap ((M+E.sq/(4*K))/h)

def initialE (M K c h : Box) : Box :=
  let E := (M/c).span (2*M/h)
  let a := tighten M K h E
  let b := tighten M K h a
  let e := tighten M K h b
  tighten M K h e

def secant (w D d τ γ E : Box) : Box :=
  let x := (1:Box)/10
  let y := 1-x
  let φ := 1/4-(w-1/2).sq
  let g := x-1/3+64*floorG*y.cube+(d-x)*(1-64*floorG*(y.sq+y*τ+τ.sq))
            -d*(2*φ-D.sq/2-E)
  (g.span (g+64*(γ-floorG)*τ.cube)).raise 0

def clipB (u D d E T B : Box) : Box :=
  (B.cap E).cap ((E+T/d-u*D)/2)

def lowBox (D K c h P Q C E B : Box) : Box :=
  let J := D+(Box.top 1 (P/c))*E/K
  let a := (-D+(2+P/c).top (1+2*Q/h)*E/K).top 0
  let ab := ((Box.span 0 E)*B).cap (E.sq/4)
  K*(C.sq*ab+J.sq/4+a.sq/12)

def highBox (D K q t d h P Q E ch : Box) : Box :=
  K*(D.sq/4-ch/2+K.sq*(d+E/(2*h)).sq/((K+t)*(K+q)))+P.top Q*E

def minBox (D K c h P Q C E : Box) : Box :=
  let J := D+(Box.top 1 (P/c))*E/K
  let F := -D+(Box.top 1 (Q/h))*E/K
  (4*(J+F.top 0)+2*(C*E))/3

structure State where
  E : Box
  B : Box
  T : Box

def refine (w D d τ γ u K c h M P Q C hi : Box) (a : State) : State :=
  let B := clipB u D d a.E a.T a.B
  let E := (a.E.cap ((M+a.E*B/K)/h)).raise ((M-D*B)/h)
  let v := secant w D d τ γ E
  let l := lowBox D K c h P Q C E B
  ⟨E, B, ((a.T.raise v).raise (d*(u*D-E))).cap (l.top hi)⟩

end FirstData

open FirstData

def First (w D d : Box) : FirstData :=
  let q := (w+D/2).cap (518/1000)
  let t := (w-D/2).raise (242/1000)
  let u := 1-2*w
  let K := u+d
  let τ := 1-d
  let c := q-d
  let h := t-d
  let ch := chBox w D d c h
  let M := mBox w D d u τ ch
  let γ := gammaCap d τ ch
  let E := initialE M K c h
  let T := (secant w D d τ γ E).raise (d*(u*D-E))
  let B := clipB u D d E T (Box.span 0 E)
  let P := t+B/h
  let Q := q+(Box.span 0 E)/c
  let C := (P.top Q)/(h*K)
  let hi := highBox D K q t d h P Q E ch
  let lo := lowBox D K c h P Q C E B
  let a := T.cap (lo.top hi)
  let refine' := refine w D d τ γ u K c h M P Q C hi
  let b := refine' ⟨E,B,a⟩
  let y := refine' b
  let β := clipB u D d y.E y.T y.B
  let m := minBox D K c h P Q C y.E
  let Cp := (P.top Q+m)/(h*K)
  let reject := t.empty || q.empty || M.empty || γ.empty || T.empty || B.empty ||
    a.empty || b.E.empty || b.B.empty || b.T.empty ||
       y.E.empty || y.B.empty || y.T.empty || β.empty
  let ready := hi.negative && (m+Q*β/(h*K)).below h
  ⟨reject, ready, q, t, u, K, τ, c, h, γ, y.E, β, y.T, C, Cp⟩

end Colouring.Sharp
