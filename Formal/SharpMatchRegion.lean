module

public import SharpMatchGap

@[expose] public section


/-! K06. Exclude a large relative gap in the current representative,
before changing any shell. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Given
variable {N z h e κ H i j A B:ℝ}

lemma deletion_base (a:Given N z h e κ H i j A B) :
    4*Matching.Q₀-1/6-H/4+0.084^3/12+z*(0.040625-9*z/64)≤0 := by
  have hw:=a.inputs.choose_spec.sharp_shift (j+h+z) a.cap (by linarith only [a.narrow])
  rw [←a.price] at hw
  unfold Support.δ Cubic.Q₀ at hw
  unfold Matching.Q₀
  rw [a.midpoint]
  linarith only [hw,a.zp,sq_nonneg z,mul_nonneg a.cp.le a.ga,mul_nonneg a.cp.le (sq_nonneg (j-(1-h)/2)),
    pow_le_pow_left₀ (by norm_num) a.high.le 3,pow_nonneg a.zp.le 3,
    mul_nonneg a.zp.le (show 0≤h^2/4-h/8+0.016 by linarith only [a.cap,sq_nonneg h]),
    mul_nonneg (sq_nonneg z) (show 0≤3*h/16+0.245-23/64+9/64 by linarith only [a.hp])]

end Colouring.Continuum.Residual.Localize.Given
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large WeightedLayer Localize.Child
variable {f g h : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

def upper_test (k:Rule) (r:I) :=
  let d:=Step.coreD k/Step.coreK k r
  0.30 ≤ d → d<0.725 → WeightedLayer.total k/(Step.coreK k r)^2 < d*(1-d) → Step.wide k r

include a b c
theorem narrow_gap (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) (trial:Extension g h l)
    (hu:upper_test (residual g l) r) :
    matchD g l/matchK g l<0.30 := by
  obtain ⟨_,_,hx,_⟩:=Lift.forward_only a b c hp hr
  obtain ⟨d,_,hd,hm⟩:=comparison a b c hp hr hx trial
  have he:=parameters a b c
  have hw:=he.joint_data
  have hd':1.8*z g< matchD g l:=(match_inputs a b c hp hr hx).2.1
  have hk:0.29< matchK g l:=he.kmin
  have hk':matchK g l≤0.625:=hw.ku
  have hf:0.144< matchF g l:=he.fmin
  have hs:=forward_scale a b c hp hr
  obtain ⟨h₁,h₂,h₃,h₄⟩:=scale_core a b c hp hr
  refine Matching.compare_gap (by linarith only [hk]) (by linarith only [hk'])
    (by unfold matchK; linarith only [he.sum]) he.difference_upper.le he.zp.le hd'.le
    he.narrow.le he.ga he.first_width.le (by linarith only [he.capH]) he.right_bound.le
    (by linarith only [Tree.r_bounds.1]) (by linarith only [Tree.r_bounds.2])
    (by unfold matchK matchD mid;ring) (by linarith only [hf])
    (by unfold matchK matchD matchF;ring) he.Nlo.le he.inputs.choose_spec.hi
    (matching_positive a b c).le rfl hd he.inputs.choose_spec.floor he.kappa he.deletion_base
    (Localize.Match.charge_lower (by linarith only [hk]) (by linarith only [hk'])
      he.pos.le (floor_exact a b c)) hm ?_ (net_lower a b c)
  intro h₁' h₂' h₃'
  apply wide_net a b c hp hr
  unfold upper_test at hu
  rw [h₄] at hu
  apply hu h₁' h₂'
  rw [←hs.area,←h₁,mul_pow,mul_div_mul_left _ _ (pow_pos hs.dp 2).ne'] at h₃'
  rw [←h₁]
  exact h₃'

#print axioms narrow_gap
end Colouring.Continuum.Residual.Arms.Swap
