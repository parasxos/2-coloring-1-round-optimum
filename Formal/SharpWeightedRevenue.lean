module

public import SharpWeightedUpper
public import StrictWeightedRemove
public import StrictWeightedScore

@[expose] public section


/-! W07 to W08. The reward on the deleted interval has exactly the
same excess polynomial as the one derived from the strip count. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large
variable {f g h : Rule} {e X s m l : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)


set_option maxHeartbeats 1300000 in
private lemma convert_revenue {q t u z H α β U e L κ:ℝ}
    (hu:0<u) (hs:u=1-q-t) (hz:z=q-t) (hh:H=t-L) (hk:κ=(t+e)*(u*(q-e)))
    (hd:iscore q t u e L κ -
      (1-2*t)*(2*(u+H)^2*z+2*(u+H)*z^2+z^3)+z^2*((u+H+z)^2+(u+H)^2)-
      (H+z)*z*(U+z*β) - (H+z)*((u-z)*(u+H)^2+u*e*(z-e)-z*(U-H*β))+
      (H+z)^2*((u-z)*((u+H-α)+(u+H-β))-(u+H-α)*(u+H-β)) ≤
      ((3+κ)/8)*(u-z)^4) :
    Cubic.Q (1/u) (z/u) (e/u) ≤ Localize.revenue (1/u) (z/u) (H/u) (e/u) κ
      ((α-H)/u) ((β-H-z)/u) := by
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_right _ (pow_pos hu 4)
  refine le_trans (le_of_eq ?_) (sub_nonpos.mpr hd)
  unfold Cubic.Q Localize.revenue iscore iprim
  dsimp only
  field_simp
  subst κ u z H
  ring

def BottomAction (f g h:Rule) (l:I) : Prop :=
  ∀ᵐ x:I,x∈initial g l → action g h l x =
    price g*Strip.L g l^2+u g*bCut f*(Large.gap g-bCut f)-Large.gap g*(U g l-height g l*β g l)

include a b c
theorem revenue (ha:BottomAction f g h l) :
    Cubic.Q (1/u g) (Large.gap g/u g) (bCut f/u g) ≤
      Localize.revenue (1/u g) (Large.gap g/u g) (height g l/u g) (bCut f/u g) Sharp.κ₀
        (i₀ g l/u g) (j₀ g l/u g) := by
  have hw := deletion_of a b c (regime a b c) ha
  have hk := OneFlat.paired_kappa a b
  rw [c.pure,sub_zero] at hk
  rw [score_formula a b c (regime a b c),height_id,
    show rows g l=u g+height g l-α g l by rw [α,height_id];ring,
    show cols g l=u g+height g l-β g l by rw [β,height_id];ring] at hw
  exact convert_revenue (upos a.term.sel) rfl rfl (by change 1-(l:ℝ)-(1-t g)=t g-l;ring) hk hw

#print axioms revenue
end Colouring.Continuum.Residual.Arms.Swap
