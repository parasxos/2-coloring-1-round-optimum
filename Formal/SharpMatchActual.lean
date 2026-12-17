module

public import SharpMatchExtend
public import SharpMatchPositive

@[expose] public section


/-! K04. Compare an exact expansion at the parent ratio with the
original score before adding its first new strip. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large WeightedLayer Localize.Child
variable {f g h : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

open Colouring.Matching

def Extension (g h:Rule) (l:I) :=
  let K:=matchK g l
  let D:=matchD g l
  let x:=matchX g l
  let F:=matchF g l
  let A:=costA g l
  let k:=1-z g
  ∀ (n:ℕ) (d:ℝ),0<n → 0<d → d≤D → (n:ℝ)*d=x →
    (md g h l-Localize.Match.base k K)-x*(F*A+x*A/2+K*D^2/4)+x*d*((K*D-A)/2-K*d/3) ≤
      (3+Sharp.κ₀)/8*(k+2*x)^4-Localize.Match.base (k+2*x) K

def compared (f g:Rule) (l:I) (d:ℝ) :=
  let K:=matchK g l
  let D:=matchD g l
  let x:=matchX g l
  let F:=matchF g l
  let A:=costA g l
  let N:=1/u g
  let H:=mid g l
  let FQ:=Localize.Match.charge K H (matchQ f g)
  32*A*(x*F+x^2/2+x*d/2-(H+z g/2)*(F+z g)) ≥
    32*Matching.P₀ K D H (z g) N FQ - (4*K/3)*max (K*N-(1-z g)) D*D^2

private lemma binary_scaled {N K z e κ:ℝ}
    (h:κ*N^3=(N-1)^2/4-(e-z/2)^2) :
    (3+κ)/8*(K*N)^4-Localize.Match.base (K*N) K=Cubic.Q N z e*K^4 := by
  unfold Localize.Match.base Cubic.Q
  linear_combination K^4*N/8*h

include a b c
theorem comparison (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) (hx:JointFlat (residual g l))
    (trial:Extension g h l) : ∃ d:ℝ,0<d ∧ d≤ matchD g l ∧ compared f g l d := by
  obtain ⟨m,d,hm,hd,hu,hw,he⟩:=have_extension a b c hp hr hx
  refine ⟨d,hd,hu,?_⟩
  have hs:=trial m d hm hd hu hw
  rw [show 1-z g+2*matchX g l=matchK g l*(1/u g) by unfold matchX;ring,
    binary_scaled (parameters a b c).inputs.choose_spec.kappa] at hs
  have hh:=md_lower a b c
  unfold Localize.Match.floor at hh
  unfold compared
  dsimp only
  have hl : leftWidth g l=matchF g l+z g:=by unfold matchF;ring
  rw [hl] at hh
  linarith only [hs,he,hh]

theorem area_pos (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) (hx:JointFlat (residual g l))
    (trial:Extension g h l) : 0<costA g l := by
  obtain ⟨d,_,_,hd⟩:=comparison a b c hp hr hx trial
  have v:=parameters a b c
  have w:=v.joint_data
  have hw:=Localize.Match.positive w.kp w.ku
    (show 0.104≤ mid g l by linarith only [w.hl,v.zp]) w.hu v.zp.le w.zu
    (show 0< matchD g l by
      have hh:1.8*z g< matchD g l:=(match_inputs a b c hp hr hx).2.1
      linarith only [hh,v.zp]) w.du v.Nlo.le v.inputs.choose_spec.hi (floor_exact a b c)
  refine lt_of_le_of_ne v.ga fun he=>?_
  unfold compared at hd
  dsimp only at hd
  rw [←he, mul_zero,zero_mul] at hd
  exact hw.not_ge (sub_nonpos.mp hd)

#print axioms comparison
#print axioms area_pos
end Colouring.Continuum.Residual.Arms.Swap
