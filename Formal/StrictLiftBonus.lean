module

public import StrictLiftPrimal

@[expose] public section


/-! W11–W18. Recover the diagonal gift exactly and price its contribution by the chord inequality. -/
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

lemma bonus_le (d:State f r) (hc:Cap f r) (hc':Cap (flipOuter f) r)
    (hk:0<1+(r:ℝ)-q f-t f) (hr:Law S ρ) (hs:S⊆lens f) :
    bonus f r ρ≤WeightedLayer.total f/(1+(r:ℝ)-q f-t f)*shift (flipOuter f) ρ := by
  let K:=1+(r:ℝ)-q f-t f
  have he:∀ᵐ x:I,x∈S→ gift f r x≤WeightedLayer.total f/K*WeightedLayer.rise (flipOuter f) x := by
    filter_upwards [hc',volume.ae_ne (0:I)] with x hw hx hs'
    let v:=WeightedLayer.rise (flipOuter f) x
    have hv:0≤v:=WeightedLayer.rise_pos _ (lt_of_le_of_ne x.2.1 hx.symm)
    have hv':v≤K:=by
      have hh: v≤1+(r:ℝ)-t f-q f:=hw (hs hs').2
      unfold K;linarith only [hh]
    have hi:=(rise_bd d.alt).int
    rw [WeightedLayer.total,←integral_div,←integral_mul_const]
    apply setIntegral_mono_on_ae ((((integrable_const v).add hi).sub
      (integrable_const K)).sup (integrable_const _)).integrableOn
      ((hi.div_const _).mul_const _).integrableOn measurableSet_Iio
    filter_upwards [hc,volume.ae_ne (0:I)] with y hy h0 he
    have hp:=WeightedLayer.rise_pos f (lt_of_le_of_ne y.2.1 h0.symm)
    have hy':WeightedLayer.rise f y≤K:=hy he
    rw [div_mul_eq_mul_div,le_div_iff₀ hk]
    change max (v+_-K) 0*K≤_
    rcases le_total (v+WeightedLayer.rise f y-K) 0 with h|h
    · rw [max_eq_right h,zero_mul];exact mul_nonneg hp hv
    rw [max_eq_left h]
    change _≤_*v
    linarith only [mul_nonneg (sub_nonneg.mpr hv') (sub_nonneg.mpr hy')]
  rw [shift,←Hessian.avg_smul]
  apply integral_mono_ae (hr.bd.mul (gift_bd d.alt r)).int
    (hr.bd.mul ((Bounded.const _).mul (rise_bd d.flip.alt))).int
  filter_upwards [he] with x hx
  by_cases hh:x∈S
  · exact mul_le_mul_of_nonneg_left (hx hh) (hr.pos _)
  simp [hr.supp _ hh]

lemma shift_pos (ha:Alternating f) (hr:Law S ρ) :
    0≤ shift f ρ := by
  refine hr.le_avg (rise_bd ha).int ?_
  filter_upwards [volume.ae_ne (0:I)] with x hx _
  exact WeightedLayer.rise_pos _ (lt_of_le_of_ne x.2.1 hx.symm)

lemma short_lens (d:Swap.Ready f r) : short f r⊆lens f :=
  fun _ hx=>⟨short_left d hx,hx.1⟩

lemma short_lower (d:State f r) (o:WeightedLayer.Stable f r) (hc':Cap (flipOuter f) r)
    (h:Swap.Ready f r) (hg:Swap.ShortGap f r) (hr:Law (short f r) ρ) :
    lowValue f r-tax f r ρ-shift (flipOuter f) ρ*shift f ρ+bonus f r ρ ≤ matrix (kernel f r) ρ ρ ∧
    bonus (flipOuter f) r ρ=0 := by
  refine ⟨low_estimate d hc' hr (short_lens h) (gift_bd d.alt r) (diagonal h d o hg),?_⟩
  apply integral_eq_zero_of_ae
  filter_upwards with x
  by_cases hx:x∈short f r
  · simp [h.gift_zero hg hx.2]
  simp [hr.supp _ hx]

#print axioms bonus_le
#print axioms short_lower

end Colouring.Continuum.Residual.Arms.Lift
