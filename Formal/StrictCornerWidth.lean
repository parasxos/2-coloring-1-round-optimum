module

public import StrictCornerDisc
public import TreeWeightedSelected

@[expose] public section


/-! W09. At the right edge of the initial interval the reverse width is strictly below the height. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)

open Hessian (W W_false W_true K F₂ Z kernel)
open ResetData
variable (d:Regime g h l)

include a b c d
theorem rise_axis (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    ∀ᵐ x:I,(x<lowerCut (residual g l) →
      leftCost g l (ι g l x)=Strip.L g l*((upperTrace (residual g l) x:ℝ)-q (residual g l))) ∧
      (x<lowerCut (flipOuter (residual g l)) →
      rightCost g l (ι g l x)=Strip.L g l*((upperTrace (flipOuter (residual g l)) x:ℝ)-t (residual g l))) := by
  have hq := (child_gap a c.blocks).1
  have hu := residual_alt hq a.flat.alt
  have hs := Swap.response a b c d hr
  have hp : 0<r := show 0<(r:ℝ) from pos_of_mul_pos_right (hr.symm ▸ d.phase.pos)
    (show 0≤Strip.L g l from sub_nonneg.mpr hq.le)
  filter_upwards [Swap.rows a b c d,WeightedLayer.select_row hu hs hp,
    WeightedLayer.select_row (flipOuter_alt hu) hs.flip hp] with x hx he hf
  constructor
  · intro hx'
    rw [leftCost,hx.1,he hx',tailWidth,mul_sub _ _ (q _),(Swap.cuts a b c d).1,β]
    ring
  intro hx'
  rw [rightCost,hx.2.1,hf hx',tailWidth,mul_sub _ _ (t _),(Swap.cuts a b c d).2,α]
  ring

omit a b c d in
lemma mono_right (hg:Measurable g) (ha:Alternating g) (l:I) : Antitone (rightCost g l) := by
  intro x y he
  apply sub_le_sub_left
  rw [←specIn_mass hg,←specIn_mass hg]
  exact measureReal_mono fun z hz => ⟨hz.1,(show outDeg g (z,y)≤outDeg g (z,x)
    from mass_mono fun _ => ha le_rfl he le_rfl).trans hz.2⟩

omit d in
lemma B_strict : B₀ g l < height g l*(α g l-cRank g l) := by
  have hw := Mark.wide a b c
  have h₀ : B₀ g l ≤ W₀ g l 0.16/j₀ g l :=
    (le_div_iff₀ (j_pos c)).mpr (by rw [mul_comm];exact B_budget a b c (Mark.small_payment a b c) (border a b c).alpha.le)
  have hc : B₀ g l*(Large.gap g+i₀ g l*(height g l+Large.gap g)/height g l) <
      height g l*i₀ g l*(i₀ g l-Large.gap g) :=
    (mul_le_mul_of_nonneg_right h₀ (add_nonneg (d_pos a c).le
      (div_nonneg (mul_pos (i_pos c) (h_pos a c)).le c.pos.le))).trans_lt hw.first
  have hp : i₀ g l ≤ i₀ g l*(height g l+Large.gap g)/height g l :=
    (le_div_iff₀ c.pos).mpr (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (d_pos a c).le)
      (i_pos c).le)
  apply lt_of_mul_lt_mul_left _ (i_pos c).le
  have hu := mul_le_mul_of_nonneg_left (hp.trans (le_add_of_nonneg_left (d_pos a c).le)) (B_nn a b c)
  rw [show α g l-cRank g l=i₀ g l-Large.gap g from by unfold cRank i₀;ring]
  linarith only [hu,hc]

theorem narrow_exists :
    ∃ x:I,x∈rightSet g l ∧ (x:ℝ)<(σ l:ℝ)-cRank g l ∧ rightCost g l x<height g l := by
  by_contra! h
  have he : (∫ _ in rightSet g l \ initial g l,height g l)≤
      ∫ x in rightSet g l \ initial g l,rightCost g l x := by
    refine setIntegral_mono_on_ae (integrable_const _) (right_bd a.flat.meas l).int.integrableOn
      ((H_meas ..).diff (H_meas ..)) ?_
    let u : I := ⟨(σ l:ℝ)-cRank g l,
      by have hw := d.phase.size;unfold Strip.L at hw
         linarith only [hw,show 0≤q g from (lowerCut g).2.1],
      (sub_le_self _ d.phase.pos.le).trans (σ l).2.2⟩
    filter_upwards [volume.ae_ne u] with x hx hx'
    apply h x hx'.1
    exact show x<u from lt_of_le_of_ne (le_of_not_gt fun hu=> hx'.2 ⟨hx'.1.1,hu⟩) hx
  have hi : (∫ x in initial g l,rightCost g l x)=0 := by
    apply integral_eq_zero_of_ae
    rw [EventuallyEq,ae_restrict_iff' (H_meas ..)]
    exact (initial_narrow a b c d).mono fun _ hv hm => (hv hm).2.1
  rw [setIntegral_const,smul_eq_mul,measureReal_sdiff d.phase.sa (H_meas ..),
    setIntegral_sdiff (H_meas ..) (right_bd a.flat.meas l).int.integrableOn d.phase.sa,
    hi,sub_zero,H_mass (α_pos c).le (α_cap ..),H_mass d.phase.pos.le d.phase.size,mul_comm] at he
  exact (B_strict a b c).not_ge he

#print axioms rise_axis
#print axioms narrow_exists


end Colouring.Continuum.Residual.Arms
