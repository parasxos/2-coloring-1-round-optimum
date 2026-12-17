module

public import SharpMatchCaps
public import SharpMatchOrientation

@[expose] public section


/-! W18. The choice at equality forces the projected edge to coincide
with the lower cut as soon as the terminal length is short. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large WeightedLayer Localize.Child
variable {f g h : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

lemma Ready.undisplaced (d:Ready f r) (hb:plateauLength (flipOuter f)<t f-r)
    (he:∀ᵐ x:I,x∈Lift.short f r → WeightedLayer.rise f x=0) :
    plateauRank f=lowerCut f := by
  refine le_antisymm (le_of_not_gt fun hw=>?_) d.fit.left
  let R:I:=⟨(r:ℝ)+plateauLength (flipOuter f),by
    exact add_nonneg r.2.1 (sub_nonneg.mpr (plateauCut_box _).2),
    by linarith only [hb,show t f≤1 from (lowerCut (flipOuter f)).2.2]⟩
  have hh : ∀ᵐ x:I,x<R → upperTrace f x=lowerCut f := by
    filter_upwards [he] with x hx hy
    have hz : (x:ℝ)<(r:ℝ)+plateauLength (flipOuter f):=hy
    apply Subtype.ext
    exact sub_eq_zero.mp (hx ⟨show (x:ℝ)<t f by linarith only [hz,hb],hz⟩)
  have hc:=center_fiber d.fit.response
  obtain ⟨x,hx,hx',hi,hz⟩:=regular_between (lowerCut f).2.1 hw (plateauRank f).2.2
    ((inverseD_ae d.fit.alt).and (ae_fwd (d.fit.plateau.and hc)))
  obtain ⟨y,hy,⟨hu,hv⟩,hy'⟩:=high_hit d.fit.top
    (hz.and (inverseD_ae (flipOuter_alt d.fit.alt)))
  have ht:threshold f (x,y)≠1 := fun h=>hx'.not_ge (hu.mp h).1.le
  obtain ⟨z,hj,hk⟩:=high_hit (lt_of_le_of_ne (threshold f (x,y)).2.2 ht) hv
  have hv₁ : (r:ℝ)+plateauLength (flipOuter f)≤ inverseTrace f x :=
    inverse_floor hh (le_of_lt (show lowerCut f<x from hx))
  have hv₂:=d.fit.inverse_dual hy.1 hy.2
  have h₁:=upper_inverse d.fit.meas d.fit.alt x hj.2
  have h₂:=upper_inverse (flipOuter_meas d.fit.meas) (flipOuter_alt d.fit.alt) y hj.2
  rw [hi] at h₁
  rw [hy',hv₂] at h₂
  apply hj.1.not_ge
  apply threshold_of_bit d.fit.alt
  apply hk.mpr
  change (inDeg f (x,z):ℝ)+(inDeg (flipOuter f) (y,z):ℝ)≤1-(r:ℝ)
  change (r:ℝ)+(1-(plateauRank (flipOuter f):ℝ))≤ inverseTrace f x at hv₁
  linarith only [hv₁,h₁,h₂]

include a b c
theorem no_large_b_flip (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) (v:reverseCaps g l) :
    plateauLength (residual g l)<q (residual g l)-r := by
  have s:=forward_scale a b c hp hr
  apply lt_of_mul_lt_mul_left _ s.dp.le
  rw [s.right']
  change projL g l<rightWidth g l
  linarith only [v.thin,(parameters a b c).difference_lower]

#print axioms Ready.undisplaced
#print axioms no_large_b_flip
end Colouring.Continuum.Residual.Arms.Swap
