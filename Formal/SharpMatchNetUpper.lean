module

public import SharpMatchDecision
public import SharpMatchCore

@[expose] public section


/-! K09. The price of the known strips is bounded separately,
so only the uncovered height enters the cubic charge. -/
noncomputable section
namespace Colouring.Matching.Slim
open Colouring.Continuum Residual.Arms.Step
variable {K D F A z R s v S:ℝ}

lemma price_shift (hk:0<K) (hs:0<s) (ha:0≤A) (hv:v≤F)
    (ht:F-v≤ max D (K/8+2*D/5))
    (he:S≤ s^4*(v*3*K*D^2/16+(F-v)*K^3*Large.GH (D/K)+((F-v)*K+(F-v)^2/2)*A)) :
    S/(s*K)^4≤allowed (s*F/(s*K)) (D/K) (s^2*A/(s*K)^2) := by
  have hl : limit (D/K)=max D (K/8+2*D/5)/K := by
    unfold limit
    rw [← max_div_div_right hk.le]
    congr 1
    field_simp
  have hm:0≤(F-v)/K:=div_nonneg (sub_nonneg.mpr hv) hk.le
  have hw:(F-v)/K≤limit (D/K):=by rw [hl];exact div_le_div_of_nonneg_right ht hk.le
  have hh:3*(D/K)^2/16≤Large.GH (D/K) :=
    le_trans (by linarith only [sq_nonneg (D/K)] : 3*(D/K)^2/16≤(D/K)^2/4)
      ((le_max_right ..).trans (le_max_left ..))
  rw [mul_div_mul_left _ _ hs.ne',mul_pow s K 2,mul_div_mul_left _ _ (pow_pos hs 2).ne']
  have hu : S/(s*K)^4≤(F/K-(F-v)/K)*3*(D/K)^2/16+
      ((F-v)/K)*Large.GH (D/K)+((F-v)/K+((F-v)/K)^2/2)*(A/K^2) := by
    generalize Large.GH (D/K)=G at *
    field_simp
    linarith only [he]
  refine hu.trans ?_
  unfold allowed
  linarith only [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hh),
    mul_le_mul_of_nonneg_right (add_le_add hw
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hm hw 2) (by norm_num : (0:ℝ)≤2)))
      (div_nonneg ha (sq_nonneg K))]

lemma active_shift (hk:0<K) (hs:0<s) (F R z:ℝ) :
    (s*F/(s*K))^2/2+(s*R)*(s*F+z)/(s*K)^2=(F/K)^2/2+R*(F+z/s)/K^2 := by
  field_simp
end Colouring.Matching.Slim

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large WeightedLayer Localize.Child
variable {f g h : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

open Colouring.Matching.Slim
include a b c
theorem narrow_net (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) (v:ℝ)
    (hv:v≤Step.coreF (residual g l) r)
    (ht:Step.coreF (residual g l) r-v≤ max (Step.coreD (residual g l))
      (Step.coreK (residual g l) r/8+2*Step.coreD (residual g l)/5))
    (hb:Step.active (residual g l) r v (z g/dil g l))
    (hn:Step.narrow (residual g l) r v) :
    let K:=matchK g l
    let d:=matchD g l/K
    let F:=matchF g l
    (F/K)^2/2+(mid g l+z g/2)*(F+z g)/K^2≤
      (1+d)^2/4+Step.limit d+Step.limit d^2/2 ∧
    expense g h l/K^4≤allowed (F/K) d (costA g l/K^2) := by
  dsimp only
  have w:=forward_scale a b c hp hr
  have a₀:=source a b c hp hr
  obtain ⟨hl,_,hf,hq⟩:=scale_core a b c hp hr
  have hm : 0≤WeightedLayer.total (residual g l) := by
    apply nonneg_of_mul_nonneg_right _ (pow_pos w.dp 2)
    rw [w.area]
    exact (parameters a b c).ga
  have he:=net_scaled a b c hp hr hn
  have h₁:=price_shift a₀.positive w.dp hm hv ht he
  rw [hq,hl,hf,w.area] at h₁
  refine ⟨?_,h₁⟩
  have h₂:=Step.active_bound a₀ hv ht hb
  rw [hq,←active_shift a₀.positive w.dp] at h₂
  rw [hf,hl,w.c] at h₂
  rwa [show mid g l+z g/2=y g l+z g by unfold mid;ring]

#print axioms narrow_net
end Colouring.Continuum.Residual.Arms.Swap
