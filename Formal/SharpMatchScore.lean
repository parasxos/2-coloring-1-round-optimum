module

public import SharpMatchCuts
public import TreeStepData

@[expose] public section

/-! W17 and K02. The reward on the deleted interval has exactly the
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
private lemma md_normal {q t u z H α β U e L κ:ℝ}
    (hu:0<u) (hs:u=1-q-t) (hz:z=q-t) (hh:H=t-L) (hk:κ=(t+e)*(u*(q-e)))
    : (iscore q t u e L κ -
      (1-2*t)*(2*(u+H)^2*z+2*(u+H)*z^2+z^3)+z^2*((u+H+z)^2+(u+H)^2)-
      (H+z)*z*(U+z*β) - (H+z)*((u-z)*(u+H)^2+u*e*(z-e)-z*(U-H*β))+
      (H+z)^2*((u-z)*((u+H-α)+(u+H-β))-(u+H-α)*(u+H-β))) / u^4 =
    (3+κ)/8*(1-z/u)^4+Cubic.Q (1/u) (z/u) (e/u) - Localize.revenue (1/u) (z/u) (H/u) (e/u) κ
      ((α-H)/u) ((β-H-z)/u) := by
  unfold Cubic.Q Localize.revenue iscore iprim
  dsimp only
  field_simp
  subst κ u z H
  ring

include a b c
theorem md_eq :
    md g h l=(3+Sharp.κ₀)/8*(1-z g)^4+Cubic.Q (1/u g) (z g) (eCost f g) -
    Localize.revenue (1/u g) (z g) (y g l) (eCost f g) Sharp.κ₀ (leftWidth g l) (rightWidth g l) := by
  have d:=regime a b c
  have hk:=OneFlat.paired_kappa a b
  rw [c.pure,sub_zero] at hk
  have hc : volume.real (initial g l)=cRank g l := H_mass d.phase.pos.le d.phase.size
  rw [md,smaller_value a b c d,setIntegral_congr_ae (H_meas ..) (bottom_action a b c d),
    setIntegral_const,smul_eq_mul,hc,score_formula a b c d,height_id,
    show Strip.rows g l=u g+height g l-α g l by rw [α,height_id];ring,
    show cols g l=u g+height g l-β g l by rw [β,height_id];ring]
  exact md_normal (upos a.term.sel) rfl rfl (by change 1-(l:ℝ)-(1-t g)=t g-l;ring) hk

theorem floor_exact :
    8*Tree.gammaT≤Cubic.Q (1/u g) (z g) (eCost f g) := by
  have hu:=upos a.term.sel
  have hm:u g≤4/5 := by linarith only [(u_range a).2]
  have hk:=OneFlat.paired_kappa a b
  rw [c.pure,sub_zero] at hk
  apply le_of_mul_le_mul_left _ (pow_pos hu 4)
  change _ ≤ (u g)^4*Cubic.Q (1/u g) ((q g-t g)/u g) (bCut f/u g)
  rw [Cubic.binary_eq (γ:=gamma) hu rfl hk,Sharp.κ₀]
  have he : completedIidOptimum (volume : Measure I) ≤ Sharp.binary gamma (u g) := by
    refine csInf_le ?_ (Tree.envelope_feasible hu hm)
    refine ⟨0, ?_⟩
    rintro _ ⟨f,hf,rfl⟩
    exact integral_nonneg (fun _ => by unfold edgeValue; split <;> norm_num)
  linarith only [he,mul_le_mul_of_nonneg_right gamma_lower (pow_nonneg hu.le 4)]

#print axioms md_eq
#print axioms floor_exact
end Colouring.Continuum.Residual.Arms.Swap
