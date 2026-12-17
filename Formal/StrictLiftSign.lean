module

public import StrictLiftDirect
public import SharpMatchShort
public import SharpMatchCuts

@[expose] public section


/-! W11–W18. At zero displacement the transported correction has the required sign in both orientations. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Lift
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)

open Hessian (Law uniform)
open WeightedLayer (selected plateauLength plateauRank)
variable {ρ ν θ ω:I→ℝ} {S H:Set I} {V:Pair→ℝ} {F:I→ℝ} {A B C P τ ε η:ℝ}

lemma unshifted (d:Swap.Ready f r) (he:plateauRank f=lowerCut f)
    (ht:0≤WeightedLayer.excess f r) :
    0≤(1+(r:ℝ)-q f-t f)*(q f-t f-plateauLength (flipOuter f))-
      WeightedLayer.total f+WeightedLayer.total (flipOuter f) := by
  let z:=WeightedLayer.data f r (plateauRank f) (plateauRank (flipOuter f)) (plateauLength f)
  have hz:z.Valid:=d.fit.valid ht
  have hx:z.x=0:=sub_eq_zero.mpr (congrArg Subtype.val he)
  have hg:z.G=0:=le_antisymm (hz.G_le.trans_eq (by rw [hx,mul_zero])) hz.gp
  have hd:=hz.displacement
  rw [hg,mul_zero,add_zero] at hd
  change (1+(r:ℝ)-q f-t f)*(plateauLength (flipOuter f)-(q f-t f))≤
    WeightedLayer.total (flipOuter f)-WeightedLayer.total f at hd
  linarith only [hd]

include a b c
theorem sign_forward (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l)
    (d:Swap.Ready (residual g l) r) (he:plateauRank (residual g l)=lowerCut (residual g l)) :
    0≤K₀ g l*(β g l-α g l-Strip.L g l*plateauLength (flipOuter (residual g l)))-A₀ g l+B₀ g l := by
  have hv:=Swap.transport_at a b c hp hr
  have ht:=nonneg_of_mul_nonneg_right hv.nonneg (pow_pos hv.apos 3)
  have hh:=mul_nonneg (sq_nonneg (Strip.L g l)) (unshifted d he ht)
  obtain ⟨hl,hu⟩:=Swap.cuts a b c (regime a b c)
  obtain ⟨h₁,h₂⟩:=areas_at a b c hp hr
  rw [h₁,h₂,←hl,←hu,local_room a b c hr]
  linarith only [hh]

theorem sign_reverse (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l)
    (d:Swap.Ready (flipOuter (residual g l)) r)
    (he:plateauRank (flipOuter (residual g l))=lowerCut (flipOuter (residual g l))) :
    0≤K₀ g l*(α g l-β g l-Strip.L g l*plateauLength (residual g l))-B₀ g l+A₀ g l := by
  have hv:=Swap.transport_at a b c hp hr
  have ht:=nonneg_of_mul_nonneg_right hv.nonneg (pow_pos hv.apos 3)
  rw [←WeightedLayer.excess_flip hv.alt] at ht
  have hh:=mul_nonneg (sq_nonneg (Strip.L g l)) (unshifted d he ht)
  obtain ⟨hl,hu⟩:=Swap.cuts a b c (regime a b c)
  obtain ⟨h₁,h₂⟩:=areas_at a b c hp hr
  rw [h₁,h₂,←hl,←hu,local_room a b c hr]
  simp only [show ∀ f:Rule,flipOuter (flipOuter f)=f from fun _=>rfl,t] at hh ⊢
  linarith only [hh]

#print axioms sign_forward
#print axioms sign_reverse

end Colouring.Continuum.Residual.Arms.Lift
