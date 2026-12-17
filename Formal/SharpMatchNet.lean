module

public import SharpMatchShell
public import SharpMatchActual
public import StrictLiftFinal

@[expose] public section


/-! K05, K09. The shell budget in the normalized coordinates of K02. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large WeightedLayer Localize.Child
variable {f g h : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

abbrev expense (g h:Rule) (l:I) :=
  Step.net (md g h l) (1-z g) (matchK g l) (matchD g l) (matchF g l) (costA g l) Sharp.κ₀

private lemma net_ineq {K D H z Q κ k N F A m:ℝ} (hk:0<K)
    (he:Localize.Match.floor K D H z N Q A (F+z)≤ m) (hz:k=1-z) :
    Q-1/24-κ*(1+D/K)^4/8+(D/K)^3/24+(F/K)*(D/K)^2/4+
      Matching.P₀ K D H z N (Localize.Match.charge K H Q)/K^4+
        (A/K^2)*((F/K)^2/2+(H+z/2)*(F+z)/K^2) ≤ Step.net m k K D F A κ/K^4 := by
  subst k
  unfold Localize.Match.floor at he
  unfold Step.net
  field_simp
  linarith only [he]

include a b c
theorem net_lower :
    let K:=matchK g l
    let D:=matchD g l
    let H:=mid g l
    let Q:=matchQ f g
    let FQ:=Localize.Match.charge K H Q
    Q-1/24-Sharp.κ₀*(1+D/K)^4/8+(D/K)^3/24+(matchF g l/K)*(D/K)^2/4+
      Matching.P₀ K D H (z g) (1/u g) FQ/K^4+
        (costA g l/K^2)*((matchF g l/K)^2/2+(H+z g/2)*(matchF g l+z g)/K^2) ≤
          expense g h l/K^4 := by
  dsimp only
  have he:=md_lower a b c
  rw [show leftWidth g l=matchF g l+z g by unfold matchF;ring] at he
  exact net_ineq (lt_trans (by norm_num) (parameters a b c).kmin) he rfl

theorem pins_at (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) : Step.Pins (residual g l) r := by
  obtain ⟨_,_,hx,_⟩:=Lift.forward_only a b c hp hr
  obtain ⟨_,he,hh⟩:=match_inputs a b c hp hr hx
  exact raw_pins a b c hp hr (Lift.state_at a b c hp hr) hh
    (by linarith only [he,(parameters a b c).zp])

theorem scale_core (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    let k:=residual g l
    let s:=dil g l
    s*Step.coreK k r=matchK g l ∧ s*Step.coreD k=matchD g l ∧
    s*Step.coreF k r=matchF g l ∧ Step.coreD k/Step.coreK k r=matchD g l/matchK g l := by
  dsimp only
  have w:=forward_scale a b c hp hr
  have hc : dil g l*Step.coreD (residual g l)=matchD g l := by
    unfold matchD Step.coreD;linarith only [w.left,w.right]
  refine ⟨w.width,hc,w.left',?_⟩
  rw [←hc]
  exact (mul_div_mul_left _ _ w.dp.ne').symm.trans (by rw [w.width])

theorem net_scaled (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) {Y:ℝ}
    (hy:Step.AtPrice (residual g l) r Y) :
    expense g h l ≤ dil g l^4*Y := by
  have w:=forward_scale a b c hp hr
  have he:=mul_le_mul_of_nonneg_left (hy.net_le (pins_at a b c hp hr))
    (pow_nonneg w.dp.le 4)
  obtain ⟨h₁,h₂,h₃,_⟩:=scale_core a b c hp hr
  rw [←Step.net_scaled,←retained_price a c hr,(shifted a b c hr).2.2,h₁,h₂,h₃,w.area] at he
  exact he

theorem wide_net (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) (hy:Step.wide (residual g l) r) :
    let K:=matchK g l
    let D:=matchD g l
    expense g h l/K^4 ≤ (matchF g l/K)*(D/K)^2/4+Matching.C (D/K)*(costA g l/K^2) := by
  dsimp only
  unfold Step.wide at hy
  dsimp only at hy
  have hk:0< matchK g l := lt_trans (by norm_num) (parameters a b c).kmin
  rw [div_le_iff₀ (pow_pos hk 4)]
  refine (net_scaled a b c hp hr hy).trans_eq ?_
  obtain ⟨h₁,h₂,h₃,h₄⟩:=scale_core a b c hp hr
  rw [h₄,←h₁,←h₂,←h₃,←(forward_scale a b c hp hr).area]
  rw [←h₁] at hk
  field_simp

#print axioms wide_net
#print axioms net_lower
end Colouring.Continuum.Residual.Arms.Swap
