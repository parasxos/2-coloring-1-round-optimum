module

public import TreeTransportAction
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

def largerL (k:Rule) (w:I) := Action.hiL k ∪ Ioi w ×ˢ Ioi w
def smallerC (k:Rule) (w:I) := Action.hiC k \ (Ioi w ×ˢ Ioi w)
def largerR (k:Rule) (w:I) := Action.hiR k ∪ Ioi w ×ˢ Ioi w

lemma test_reward {k:Rule} (hf:Measurable k) (ha:Alternating k) (τ:ℝ) (w:I) :
    Tree.actionScore τ k (testTop (Tree.top k) w)=
      ∫ v:Pair,reward k τ (largerL k w) (smallerC k w) (largerR k w) v := by
  have hm := measurableSet_Ioi (a:=w) |>.prod (measurableSet_Ioi (a:=w))
  refine calc_reward hf τ _ ((Action.hiL_meas hf).union hm)
    ((Action.hiC_meas hf).diff hm) ((Action.hiR_meas hf).union hm) ?_ ?_ ?_
  · intro x y
    simp only [testTop,largerL,mem_union,mem_prod,mem_Ioi,← Action.lastL ha]
    split <;> tauto
  · intro x y
    simp only [testTop,smallerC,Set.mem_sdiff,mem_prod,mem_Ioi,← Action.lastC ha]
    split <;> simp_all <;> tauto
  intro x y
  simp only [testTop,largerR,mem_union,mem_prod,mem_Ioi,← Action.lastR ha]
  split <;> tauto

lemma reverse_sum (k:Rule) (τ:ℝ) (L C R:Set Pair) :
    (∫ v:Pair,reward (flipOuter k) τ (Prod.swap ⁻¹' R) (Prod.swap ⁻¹' C) (Prod.swap ⁻¹' L) v)=
      ∫ v:Pair,reward k τ L C R v := by
  have he : (∫ v:Pair,reward k τ L C R v.swap)=∫ v:Pair,reward k τ L C R v :=
    integral_prod_swap (μ:=volume) (ν:=volume) _
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards with v
  change Action.one R v.swap*(τ-N k v.2 v.1)+
    Action.one C v.swap*(τ-Action.row L v.1-Action.col R v.2)+
    Action.one L v.swap*(τ-Hessian.D k v.2 v.1)=_
  rw [reward]
  simp only [Prod.fst_swap,Prod.snd_swap]
  ring

lemma swap_ends {k:Rule} (hf:Measurable k) (ha:Alternating k) (τ:ℝ) :
    Tree.actionScore τ (flipOuter k) (Tree.top (flipOuter k)) =
    Tree.actionScore τ k (Tree.top k) := by
  have h := flipOuter_meas hf
  have v := flipOuter_alt ha
  rw [calc_reward h τ _ (Action.hiL_meas h) (Action.hiC_meas h) (Action.hiR_meas h)
      (Action.lastL v) (Action.lastC v) (Action.lastR v),
    calc_reward hf τ _ (Action.hiL_meas hf) (Action.hiC_meas hf) (Action.hiR_meas hf)
      (Action.lastL ha) (Action.lastC ha) (Action.lastR ha)]
  exact reverse_sum k τ (Action.hiL k) (Action.hiC k) (Action.hiR k)

lemma swap_test {k:Rule} (hf:Measurable k) (ha:Alternating k) (τ:ℝ) (w:I) :
    Tree.actionScore τ (flipOuter k) (testTop (Tree.top (flipOuter k)) w) =
    Tree.actionScore τ k (testTop (Tree.top k) w) := by
  have hs : Prod.swap ⁻¹' (Ioi w ×ˢ Ioi w)=Ioi w ×ˢ Ioi w := by ext v;simp
  rw [test_reward (flipOuter_meas hf) (flipOuter_alt ha),test_reward hf ha]
  have hw := reverse_sum k τ (largerL k w) (smallerC k w) (largerR k w)
  rw [largerL,largerR,smallerC,preimage_union,preimage_union,preimage_sdiff,hs] at hw
  exact hw

include a b c
theorem shell_trial (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) (w:I) :
    Tree.actionScore (1-(r:ℝ)) (residual g l) (testTop (Tree.top (residual g l)) w) ≤
    Tree.actionScore (1-(r:ℝ)) (residual g l) (Tree.top (residual g l)) := by
  have d := regime a b c
  have hq := (child_gap a c.blocks).1
  have hu := upos a.term.sel
  have hl : 0<Strip.L g l := sub_pos.mpr hq
  have ht := transport_at a b c hp hr
  have hm := measurableSet_Ioi (a:=w) |>.prod (measurableSet_Ioi (a:=w))
  have hL := (Action.hiL_meas ht.meas).union hm
  have hC := (Action.hiC_meas ht.meas).diff hm
  have hR := (Action.hiR_meas ht.meas).union hm
  have hv := trial_value a b c d hL hC hR
  rw [trial_reward a b c d hr hL hC hR subset_union_left subset_union_left] at hv
  have he := upper_charge ht.meas ht.alt ht.support ht.short (stationary a b c d hr)
  rw [length_a f h l hu,length_c,show (parent f g h l).z=Large.gap g/u g from rfl] at he
  have h₀ : Strip.L g l^3*Tree.actionScore (1-(r:ℝ)) (residual g l) (Tree.top (residual g l))+
      Large.gap g*cRank g l*β g l=bound f g l := by
    rw [← (cuts a b c d).1]
    field_simp at he
    linarith only [he]
  rw [test_reward ht.meas ht.alt]
  exact le_of_mul_le_mul_left (le_of_add_le_add_right (hv.trans_eq h₀.symm)) (pow_pos hl 3)

theorem shell_trial_flip (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) (w:I) :
    Tree.actionScore (1-(r:ℝ)) (flipOuter (residual g l)) (testTop (Tree.top (flipOuter (residual g l))) w) ≤
    Tree.actionScore (1-(r:ℝ)) (flipOuter (residual g l)) (Tree.top (flipOuter (residual g l))) := by
  have ht := transport_at a b c hp hr
  rw [swap_test ht.meas ht.alt,swap_ends ht.meas ht.alt]
  exact shell_trial a b c hp hr w

#print axioms shell_trial
#print axioms shell_trial_flip
end Colouring.Continuum.Residual.Arms.Swap
