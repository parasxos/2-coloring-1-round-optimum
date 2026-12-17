module

public import TreeTransportFinal
public import SharpChildTop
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

def ret (g:Rule) (l:I) (x:I) := σ (Tree.norm (lowerCut g) (σ l) x)

def turnPair (g:Rule) (l:I) : Pair→Pair := Prod.map (ret g l) (ret g l)

lemma turn_meas (g:Rule) (l:I) : Measurable (turnPair g l) := by
  have hm : Measurable (ret g l) := unitInterval.measurable_symm.comp (Tree.norm_meas _ _)
  exact hm.prodMap hm

lemma ret_id (hq:lowerCut g<σ l) : ∀ᵐ v:Pair,turnPair g l (ι₂ g l v)=v := by
  have hp : 0<Strip.L g l := sub_pos.mpr hq
  have he (x:I) (hx:ι g l x∈J g l) : ret g l (ι g l x)=x := by
    apply Subtype.ext
    rw [ret,unitInterval.coe_symm_eq,Tree.norm_val hq ⟨hx.1,hx.2.le⟩,ι_val hq]
    change 1-((σ l:ℝ)-Strip.L g l*(x:ℝ)-q g)/Strip.L g l=(x:ℝ)
    field_simp
    ring
  filter_upwards [ι_mem₂ hq] with v hv
  exact Prod.ext (he _ hv.1) (he _ hv.2)

def trial (g:Rule) (l:I) (L C R:Set Pair) : Plan where
  L := Action.one (turnPair g l ⁻¹' L ∪ {v|inDeg g v≤l})
  C := Action.one (turnPair g l ⁻¹' C)
  R := Action.one (turnPair g l ⁻¹' R ∪ Prod.snd ⁻¹' leftSet g l)
  X := fun _ => 0
  Y := bandBit g l
  b := 0

lemma mask_bit {A:Set Pair} (ha:MeasurableSet A) : Stripe.Bit (Action.one A) :=
  ⟨Bounded.one.indicator ha,binary _⟩

lemma valid_trial (hg:Measurable g) (l:I)
    (hl:MeasurableSet L) (hc:MeasurableSet C) (hr:MeasurableSet R) :
    Valid g l (trial g l L C R) := by
  have hm := turn_meas g l
  refine ⟨mask_bit ((hl.preimage hm).union (measurableSet_le (inDeg_meas hg) measurable_const)),
    mask_bit (hc.preimage hm),
    mask_bit ((hr.preimage hm).union ((H_meas ..).preimage measurable_snd)),Bounded.const 0,
    Bounded.one.indicator (H_meas ..),fun _ => .inl rfl,binary _,.inl rfl,?_,
    Eventually.of_forall fun _ _ => ⟨zero_mul _,mul_zero _⟩⟩
  filter_upwards with v hx hy
  refine ⟨fun h => indicator_of_mem (show v∈turnPair g l ⁻¹' L ∪ {v|inDeg g v≤l} from .inr h) _,
    fun h => (h rfl).elim,fun h => ?_⟩
  have hu : v.2∈leftSet g l := by_contra (fun e => h (indicator_of_notMem e _))
  exact indicator_of_mem (show v∈turnPair g l ⁻¹' R ∪ Prod.snd ⁻¹' leftSet g l from .inr hu) _

include a b c d
theorem trial_map (hl:Action.hiL (residual g l) ⊆ L) (hr:Action.hiR (residual g l) ⊆ R)
    (C:Set Pair) :
    ∀ᵐ v:Pair, (trial g l L C R).L (ι₂ g l v)=Action.one L v ∧
      (trial g l L C R).C (ι₂ g l v)=Action.one C v ∧
      (trial g l L C R).R (ι₂ g l v)=Action.one R v := by
  have hq := (child_gap a c.blocks).1
  have ha := residual_alt hq a.flat.alt
  filter_upwards [scaled_in a b c d,ι_mem₂ hq,ret_id hq,
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (0:I))]
    with v he hv hu hn
  have hx : inDeg g (ι₂ g l v)≤l → v∈L := fun h =>
    hl (show (inDeg (residual g l) v:ℝ)≠0 by rw [he.2.mpr h];norm_num)
  have hy : (ι₂ g l v).2∈leftSet g l → v∈R := by
    intro h
    apply hr
    have hh := (ι_H (r:=lowerCut (residual g l)) hq (cuts a b c d).1 hv.2).mp h
    exact fun hd => hh.not_ge ((lowerCut_le_upperTrace _ (lt_of_le_of_ne v.1.2.1 hn.symm)).trans
      (le_of_outDeg_zero ha hd))
  simp only [trial,Action.one,indicator,mem_union,mem_preimage,mem_ofPred_eq,hu,Pi.one_apply,
    or_iff_left_of_imp hx,or_iff_left_of_imp hy,true_and]

theorem trial_value (hl:MeasurableSet L) (hc:MeasurableSet C) (hr:MeasurableSet R) :
    payoff g h l (trial g l L C R)+Large.gap g*cRank g l*β g l ≤ bound f g l := by
  obtain ⟨w,hw,hu⟩ := c.blocks.blocks.last
  have hw' : σ l < w := by
    change 1-(l:ℝ)<(w:ℝ)
    linarith only [hw,show 0<bCut f from a.active.bpos]
  have ho := Split.best c.blocks.meas c.blocks.opt
  obtain ⟨z,hz,hz',h₀,h₁⟩ := choose_rank hw' ((basis a b c hw' hu).and (orig_score c.blocks.meas ho))
  have hg := valid_trial a.flat.meas l hl hc hr
  let A := orig h c.blocks.meas z
  let B := build hg A w
  have ha : ∀ᵐ v:Pair,Basis g l w A v := h₀ ⟨hz,hz'⟩
  have hb : ∀ᵐ v:Pair,Change g l w (trial g l L C R) A B v := by
    filter_upwards [ha] with v hv
    exact changes a.term.sel (child_gap a c.blocks).1 hv rfl rfl rfl
  have hv := score_delta a b c d hw hw' hu hg ha hb
  have ht : B.score h ≤ A.score h := (Stripe.score_top c.blocks.meas ho B.left B.center B.right).trans_eq h₁.symm
  have he : bonus g l (trial g l L C R)=Large.gap g*cRank g l*β g l := bonus_guest a c
  rw [he] at hv
  exact sub_nonpos.mp (hv ▸ sub_nonpos.mpr ht : payoff _ _ _ _ + _ - bound _ _ _ ≤ 0)

#print axioms trial_map
#print axioms trial_value
end Colouring.Continuum.Residual.Arms.Swap
