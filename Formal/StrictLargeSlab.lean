module

public import StrictLargeMass
public import LargePrimitive

@[expose] public section


/-! A12. Integration of one pure strip, also for trial rules with no optimality assumptions. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Hessian Strip Colouring.Tree Removal
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))


variable {d : I}
include a b
set_option maxHeartbeats 600000 in
theorem slab_score_cross (hh : Measurable h) (ht : lowerCut (flipOuter g)≤d) (hr : d≤r) (hw : edge g≤r)
    (he : ∀ᵐ v : T, lowerCut (flipOuter g)<v.1 → gate g v.2.1 v.2.2 → h v = true)
    (hs : piece g h r \ piece g h d =ᵐ[volume] midSet g d r ∪ endSet g d r) :
    score g h r - score g h d = prim f g r - prim f g d +
      ((r:ℝ)-d)^2*((ZPlateau.u g*(q g-t g)-area f)/2-ZPlateau.u g*((r:ℝ)-d)/3) := by
  have hm := single_mass_cross a b hh ht hr hw hs
  have hj := joint_mass_cross a b hh ht hr hw (joint_diff_of a.term.sel.orient he hs)
  rw [score,score,show ∀ x y z u v:ℝ, x*y-z-(x*u-v)=x*(y-u)-(z-v) by intros;ring,hm,hj]
  simp only [prim,ZPlateau.u,edge,unitInterval.coe_symm_eq,t,q]
  ring

theorem slab_score_of (hh : Measurable h) (hd : edge g≤d) (hr : d<r)
    (he : ∀ᵐ v : T, lowerCut (flipOuter g)<v.1 → gate g v.2.1 v.2.2 → h v = true)
    (hs : piece g h r \ piece g h d =ᵐ[volume] midSet g d r ∪ endSet g d r) :
    score g h r - score g h d = prim f g r - prim f g d +
      ((r:ℝ)-d)^2*((ZPlateau.u g*(q g-t g)-area f)/2-ZPlateau.u g*((r:ℝ)-d)/3) :=
  slab_score_cross a b hh (a.term.sel.orient.trans ((left_core a.term.sel).le.trans hd))
    hr.le (hd.trans hr.le) he hs

theorem slab_score (c : Prefix f g h l p) (k : Slab p l d r) :
    score g h r - score g h d = prim f g r - prim f g d +
      ((r:ℝ)-d)^2*((ZPlateau.u g*(q g-t g)-area f)/2-ZPlateau.u g*((r:ℝ)-d)/3) :=
  slab_score_of a b c.meas (slab_edge a b c k) k.span (entry a b c) (single_diff a b c k)

#print axioms slab_score_of
#print axioms slab_score

end Colouring.Continuum.Large
