module

public import TreeMatchCentral
public import SharpMatchActual
public import StrictLiftFinal

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large
open WeightedLayer (Guard Stable plateauRank plateauLength TerminalData)
open Collapse (Bounded bbits)
open Colouring.Tree (weight)
variable {f g h k : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)


include a b c
theorem match_pins (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    Step.Pins (residual g l) r := by
  obtain ⟨_,_,hj,_⟩:=Lift.forward_only a b c hp hr
  obtain ⟨_,hd,hx⟩:=match_inputs a b c hp hr hj
  exact raw_pins a b c hp hr (Lift.state_at a b c hp hr) hx
    (by linarith only [hd,(parameters a b c).zp])

theorem extension_at (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l)
    (d:ℝ) (hd:0≤d) (m:ℕ) :
    let K:=matchK g l
    let D:=matchD g l
    let x:=(m:ℝ)*d
    let F:=matchF g l
    let A:=costA g l
    let k:=1-z g
    (md g h l-Localize.Match.base k K)-x*(F*A+x*A/2+K*D^2/4)+x*d*((K*D-A)/2-K*d/3) ≤
      (3+Sharp.κ₀)/8*(k+2*x)^4-Localize.Match.base (k+2*x) K := by
  have hw:=forward_scale a b c hp hr
  have hu:=match_pins a b c hp hr
  have he : dil g l*(q (residual g l)-t (residual g l))=matchD g l := by
    unfold matchD;linarith only [hw.left',hw.right']
  have hh:=Insert.extended hu hw.dp (shifted a b c hr).2.2 hw.left' he hw.area a.term.sel hd m
  have hv : 1-z g-2*(leftWidth g l-z g)-matchD g l=matchK g l := by
    unfold matchK matchD;ring
  dsimp only at hh ⊢
  rw [hv] at hh
  rw [retained_price a c hr]
  exact hh

theorem extension : Extension g h l := by
  obtain ⟨r,hp,hr,_⟩:=transport a b c
  intro m d _ hd _ he
  rw [←he]
  exact extension_at a b c hp hr d hd.le m

theorem positive_area : 0<costA g l := by
  obtain ⟨r,hp,hr,_⟩:=transport a b c
  exact area_pos a b c hp hr (Lift.forward_only a b c hp hr).2.2.1 (extension a b c)

#print axioms extension
#print axioms positive_area

end Colouring.Continuum.Residual.Arms.Swap

