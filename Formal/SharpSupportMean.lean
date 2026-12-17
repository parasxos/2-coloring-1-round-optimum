module

public import SharpSupportBlocks
public import TreeWeightedSlack

@[expose] public section


/-! W06. The retained mass identity in child units. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
open Mark
open Collapse (Bounded bbits)
variable {f g h : Rule} {e X s m l i j x y : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n) (d:Regime g h l)


private lemma adjusted_identity {u t q L e z:ℝ} (D:Colouring.Weighted.Parent)
    (hu:0<u) (hs:u=1-q-t) (hd:z=q-t) (hh:D.h=(t-L)/u) (hz:D.z=z/u)
    (hL:D.L=L/u) (he:D.e=e/u) :
    ivol q t u e L -
      (2*(u+(t-L))^2*z+2*(u+(t-L))*z^2+z^3) = u^3*D.adjustedMean := by
  have ht : D.t=t/u := by rw [Weighted.Parent.t,hL,hh,← add_div,add_sub_cancel]
  have hq : D.q=q/u := by rw [Weighted.Parent.q,ht,hz,← add_div,hd,add_sub_cancel]
  have hN : D.N=1/u := by
    rw [Weighted.Parent.N,ht,hq]
    field_simp
    linarith only [hs]
  rw [Weighted.Parent.adjustedMean,Weighted.Parent.s,Weighted.Parent.a,
    Weighted.Parent.S,Weighted.Parent.P,hN,hq,ht,hh,hz,he,hL]
  unfold ivol imass
  field_simp
  subst z u
  ring

include a b c d
theorem adjusted (D:Colouring.Weighted.Parent)
    (hh:D.h=height g l/u g) (hz:D.z=Large.gap g/u g)
    (hL:D.L=(l:ℝ)/u g) (he:D.e=bCut f/u g) :
    (∫ v in J g l ×ˢ J g l ×ˢ J g l,1-bits h v)-
      Large.gap g*Arms.U g l-Large.gap g^2*β g l = (u g)^3*D.adjustedMean := by
  have h₀ : height g l=t g-l := by
    change 1-(l:ℝ)-(1-t g)=t g-l
    ring
  have hm := adjusted_mass a b c d
  rw [height_id,h₀] at hm
  rw [h₀] at hh
  rw [← adjusted_identity D (upos a.term.sel) (show u g=1-q g-t g from rfl)
    (show Large.gap g=q g-t g from rfl) hh hz hL he,hm]
  unfold rawMass
  ring

#print axioms adjusted
end Colouring.Continuum.Residual.Arms
