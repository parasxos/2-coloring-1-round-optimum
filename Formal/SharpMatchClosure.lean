module

public import SharpMatchNetUpper

@[expose] public section


/-! K10. A retained prefix with the active ordered test and the
integrated complementary price is impossible at a small relative gap. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large WeightedLayer Localize.Child
variable {f g h : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

include a b c
theorem closure (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l)
    (hu:matchD g l/matchK g l<0.30) (v:ℝ) (_hl:0≤v)
    (hv:v≤Step.coreF (residual g l) r)
    (ht:Step.coreF (residual g l) r-v≤ max (Step.coreD (residual g l))
      (Step.coreK (residual g l) r/8+2*Step.coreD (residual g l)/5))
    (hb:Step.active (residual g l) r v (z g/dil g l))
    (hn:Step.narrow (residual g l) r v) : False := by
  obtain ⟨hl,hh⟩:=narrow_net a b c hp hr v hv ht hb hn
  have he:=parameters a b c
  have hw:=he.joint_data
  have hk:0.29< matchK g l:=he.kmin
  have hk':matchK g l≤0.625:=hw.ku
  have hd':1.8*z g< matchD g l:=(match_inputs a b c hp hr
    (Lift.forward_only a b c hp hr).2.2.1).2.1
  exact Matching.Slim.decision (by linarith only [hk]) hk'
    (by linarith only [he.zp,hd']) hu (by linarith only [hw.hl,he.zp])
    (by linarith only [he.capH]) (by unfold matchK;linarith only [he.sum])
    he.ga he.first_width.le he.zp.le he.narrow.le he.Nlo.le he.inputs.choose_spec.floor he.kappa
    (by linarith only [Tree.r_bounds.2]) (by unfold matchK matchD matchF;ring)
    (Localize.Match.charge_lower (by linarith only [hk]) (by linarith only [hk'])
      he.pos.le (floor_exact a b c)) rfl hl (net_lower a b c) hh

#print axioms closure
end Colouring.Continuum.Residual.Arms.Swap
