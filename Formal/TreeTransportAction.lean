module

public import TreeTransportTable
public import TreeWeightedPremium
public import TreeWeightedBridge
public import SharpWeightedFinal

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large Hessian WeightedLayer
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n) (d : Regime g h l)
variable {L C R : Set Pair}

def reward (k:Rule) (τ:ℝ) (L C R:Set Pair) (v:Pair) :=
    Action.one L v*(τ-Hessian.D k v.1 v.2)+
      Action.one C v*(τ-Action.col R v.1-Action.row L v.2)+
      Action.one R v*(τ-N k v.1 v.2)

lemma calc_reward {k:Rule} (hf:Measurable k) (τ:ℝ) (A:Tree.Actions)
    (hl:MeasurableSet L) (hc:MeasurableSet C) (hr:MeasurableSet R)
    (el:∀ x y,A.L x y=true ↔ (x,y)∈L) (ec:∀ x y,A.C x y=true ↔ (x,y)∈C)
    (er:∀ x y,A.R x y=true ↔ (x,y)∈R) :
    Tree.actionScore τ k A = ∫ v:Pair,reward k τ L C R v := by
  have i₁ := (mask_bit hl).bd
  have i₂ := (mask_bit hc).bd
  have i₃ := (mask_bit hr).bd
  have hn := N_bd hf
  have hd := D_bd hf
  have hi := (bounded_col hr).comp (show Measurable (@Prod.fst I I) from measurable_fst)
  have hj := (bounded_row hl).comp (show Measurable (@Prod.snd I I) from measurable_snd)
  let t := Bounded.const (X:=Pair) τ
  let u := i₁.mul (t.sub hd)
  let v := i₂.mul ((t.sub hi).sub hj)
  unfold reward
  erw [integral_add (u.add v).int (i₃.mul (t.sub hn)).int,integral_add u.int v.int]
  simp only [mul_sub]
  erw [integral_sub (i₁.int.mul_const _) (i₁.mul hd).int,
    integral_sub (((i₂.int.mul_const _).sub (i₂.mul hi).int)) (i₂.mul hj).int,
    integral_sub (i₂.int.mul_const _) (i₂.mul hi).int,integral_sub (i₃.int.mul_const _) (i₃.mul hn).int]
  simp only [integral_mul_const]
  rw [Action.action_formula hf τ A hl hc hr el ec er]
  change τ*(∫ v,Action.one L v) - (∫ v:Pair,Action.one L v*Hessian.D k v.1 v.2) +
      (τ*(∫ v,Action.one R v) - (∫ v:Pair,Action.one R v*N k v.1 v.2)) +
      (τ*(∫ v,Action.one C v) - (∫ v:Pair,Action.one C v*Action.row L v.2) -
        (∫ v:Pair,Action.one C v*Action.col R v.1)) = _
  ring

include a b c d
lemma trial_sides (hl:MeasurableSet L) (hc:MeasurableSet C) (hr:MeasurableSet R)
    (el:Action.hiL (residual g l)⊆L) (er:Action.hiR (residual g l)⊆R) :
    ∀ᵐ x:I,xL g l (trial g l L C R) (ι g l x)=Strip.L g l*Action.row L x ∧
      xR g l (trial g l L C R) (ι g l x)=Strip.L g l*Action.col R x := by
  have hq := (child_gap a c.blocks).1
  have ht := valid_trial a.flat.meas l hl hc hr
  have hm := trial_map a b c d el er C
  filter_upwards [ae_fwd hm,ae_rev hm] with x hx hy
  constructor
  · unfold xL Strip.row
    erw [ι_integral hq (ht.left.bd.comp (measurable_const.prodMk measurable_id)),
      integral_congr_ae (hx.mono fun _ h => h.1)]
    congr 1
    change (∫ y,{y|(x,y)∈L}.indicator (1:I→ℝ) y)=_
    erw [integral_indicator_one (hl.preimage (measurable_const.prodMk measurable_id))]
    rfl
  unfold xR Strip.col
  erw [ι_integral hq (ht.right.bd.comp (measurable_id.prodMk measurable_const)),
    integral_congr_ae (hy.mono fun _ h => h.2.2)]
  congr 1
  change (∫ y,{y|(y,x)∈R}.indicator (1:I→ℝ) y)=_
  erw [integral_indicator_one (hr.preimage (measurable_id.prodMk measurable_const))]
  rfl

lemma trial_reward (hrank:Strip.L g l*(r:ℝ)=cRank g l)
    (hl:MeasurableSet L) (hc:MeasurableSet C) (hr:MeasurableSet R)
    (el:Action.hiL (residual g l)⊆L) (er:Action.hiR (residual g l)⊆R) :
    payoff g h l (trial g l L C R) =
      Strip.L g l^3*(∫ v:Pair,reward (residual g l) (1-(r:ℝ)) L C R v) := by
  have hq := (child_gap a c.blocks).1
  have hs := trial_sides a b c d hl hc hr el er
  have hp := (charge hrank).trans (one_price g).symm
  change (∫ v in J g l ×ˢ J g l,atom g h l (trial g l L C R) v)=_
  rw [ι_integral₂ hq (atom_bd c.blocks.meas (valid_trial a.flat.meas l hl hc hr)),
    pow_succ _ 2,mul_assoc,← integral_const_mul (Strip.L g l)]
  congr 1
  apply integral_congr_ae
  filter_upwards [trial_map a b c d el er C,scaled_in a b c d,scaled_out a b c d,
    measurePreserving_fst.quasiMeasurePreserving.ae hs,
    measurePreserving_snd.quasiMeasurePreserving.ae hs] with v hv hi ho hx hy
  rw [atom,hv.1,hv.2.1,hv.2.2,←hp,←hi.1,←ho.1,reward]
  have hx₂ := hx.2
  have hy₁ := hy.1
  change xR g l (trial g l L C R) (ι₂ g l v).1=_ at hx₂
  change xL g l (trial g l L C R) (ι₂ g l v).2=_ at hy₁
  rw [hx₂,hy₁]
  unfold Hessian.D N
  ring

#print axioms calc_reward
#print axioms trial_reward
end Colouring.Continuum.Residual.Arms.Swap
