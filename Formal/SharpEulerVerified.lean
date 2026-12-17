module

public import SharpEulerSound
public import SharpEulerCert0
public import SharpEulerCert1
public import SharpEulerCert2
public import SharpEulerCert3
public import SharpEulerCert4
public import SharpEulerCert5

@[expose] public section


/-! R11 and R12. Apply all six real-domain covers. -/
namespace Colouring.Continuum.Residual.Euler
open Colouring.Dyadic

private lemma ratio {n d:ℕ} {x:ℝ} (h : x=(n:ℝ)/d) :
    (Box.point n/Box.point d).Holds x :=
  h.symm ▸ ((Box.nat_holds n).div (Box.nat_holds d))

lemma Feasible.strict {z h s i j:ℝ} (a:Feasible z h s i j) :
    R z h j*W z h s i j < δ z h j*b z h j*i := by
  have ht := a.region.bounds
  have hj : (Box.span 0 1).Holds j :=
    Box.zero_holds.span Box.one_holds a.jpos.le (by linarith only [a.total,a.ipos,ht.1,ht.2.1])
  have he {u v w x y t:ℕ} (a' : row z h s ((u:ℝ)/1000) ((v:ℝ)/1000)
      ((w:ℝ)/1000) ((x:ℝ)/1000) ((y:ℝ)/t))
      (hc : Covered (Box.span (Box.point u/1000) (Box.point v/1000))
        (Box.span (Box.point w/1000) (Box.point x/1000)) (Box.point y/Box.point t)
        (Box.span 0 1)) : R z h j*W z h s i j < δ z h j*b z h j*i := by
    obtain ⟨_,h'⟩ := hc
    obtain ⟨hl,hu,hl',hu',hs⟩ := a'
    exact a.verify_sound (((Box.nat_holds u).div (Box.nat_holds 1000)).span
      ((Box.nat_holds v).div (Box.nat_holds 1000)) hl hu)
      (((Box.nat_holds w).div (Box.nat_holds 1000)).span
      ((Box.nat_holds x).div (Box.nat_holds 1000)) hl' hu') (ratio hs) hj h'
  rcases a.region with hr|hr|hr|hr|hr|hr
  · exact he (u:=80) (v:=90) (w:=65) (x:=68) (y:=176) (t:=1000) (by norm_num at hr ⊢;exact hr) cert0
  · exact he (u:=90) (v:=96) (w:=64) (x:=68) (y:=176) (t:=1000) (by norm_num at hr ⊢;exact hr) cert1
  · exact he (u:=96) (v:=104) (w:=62) (x:=68) (y:=168) (t:=1000) (by norm_num at hr ⊢;exact hr) cert2
  · exact he (u:=104) (v:=116) (w:=60) (x:=68) (y:=168) (t:=1000) (by norm_num at hr ⊢;exact hr) cert3
  · exact he (u:=116) (v:=145) (w:=57) (x:=68) (y:=168) (t:=1000) (by norm_num at hr ⊢;exact hr) cert4
  exact he (u:=96) (v:=125) (w:=68) (x:=81) (y:=105) (t:=676) (by norm_num at hr ⊢;exact hr) cert5

#print axioms Feasible.strict
end Colouring.Continuum.Residual.Euler
