module

public import TreeSegmentFinal

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap.Lifting
open ZPlateau Strip Large Hessian
open WeightedLayer (Guard Stable)
open Collapse (Bounded bbits)
open Colouring.Tree (weight)
variable {f g h k : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)
variable {v w : I → ℝ} {τ:ℝ}

def moment (k:Rule) (v:I→ℝ) := ∫ x:T,Split.mass₃ v x * bits k x
def score (k:Rule) (τ:ℝ) (v:I→ℝ) := Split.value k v+(τ-(∫ x,v x))*moment k v
def cube (g:Rule) (l:I) := J g l ×ˢ J g l ×ˢ J g l
def patch (g h:Rule) (l:I) (k:Rule) : Rule := fun p=>
  if p∈cube g l then !(k (back g l p.1,back g l p.2.1,back g l p.2.2)) else h p

lemma measurable (hh:Measurable h) (hk:Measurable k) (g:Rule) (l:I) :
    Measurable (patch g h l k) :=
  Measurable.ite (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))
    ((measurable_of_finite Bool.not).comp (hk.comp (((back_meas g l).comp measurable_fst).prodMk
      (((back_meas g l).comp measurable_snd.fst).prodMk ((back_meas g l).comp measurable_snd.snd))))) hh

lemma patch_map (hq:lowerCut g<σ l) (k:Rule) :
    ∀ᵐ p:T,1-bits (patch g h l k) (ι₃ g l p)=bits k p := by
  filter_upwards [ι_mem₃ hq] with p hp
  have he : patch g h l k (ι₃ g l p) = !(k p) := by
    rw [patch,ite_eq_left (show ι₃ g l p ∈ cube g l from hp)]
    exact congrArg (fun x:T=> !(k x)) (Prod.ext (back_ι hq hp.1)
      (Prod.ext (back_ι hq hp.2.1) (back_ι hq hp.2.2)))
  rw [←bit_as,←bit_as,he]
  cases k p <;> norm_num [bit]

lemma moment_plain (hk:Measurable k) : moment k 1=Tree.M (event k) := by
  simp only [moment,Split.mass₃,Pi.one_apply,one_mul,bits]
  exact integral_indicator_one (event_meas hk)

lemma score_plain (hk:Measurable k) (r:I) : score k (1-(r:ℝ)) 1 = WeightedLayer.value k r := by
  rw [score,Split.plain hk,moment_plain hk,WeightedLayer.value]
  simp only [Pi.one_apply,integral_const,probReal_univ,one_smul]
  ring

def diff (h k:Rule) (v:I→ℝ) (τ:ℝ) (p:T) :=
  Split.mass₃ v p*(bits k p-bits h p)*(τ-Split.inc h v (p.1,p.2.1)-Split.out k v p.2)

lemma bounded_diff (hh:Measurable h) (hk:Measurable k) (hv:Bounded v) (τ:ℝ) :
    Bounded (diff h k v τ) :=
  ((Split.b₃ hv).mul ((bbits hk).sub (bbits hh))).mul
    (((Bounded.const τ).sub ((Split.binc hh hv).comp
      (measurable_fst.prodMk measurable_snd.fst))).sub ((Split.bout hk hv).comp measurable_snd))

lemma score_diff (hh:Measurable h) (hk:Measurable k) (hv:Bounded v) (τ:ℝ) :
    score k τ v-score h τ v=∫ p,diff h k v τ p := by
  have hi := ((Split.b₃ hv).mul (bbits hk)).int
  have hj := ((Split.b₃ hv).mul (bbits hh)).int
  have he:= (bounded_diff hh hk hv (∫ x,v x)).int
  rw [score,score,add_sub_add_comm,Split.int_val hh hk hv,←mul_sub,moment,moment]
  change (∫ p,diff h k v (∫ x,v x) p)+_ = _
  erw [←integral_sub hi hj,←integral_const_mul,←integral_add he ((hi.sub hj).const_mul _)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [diff,Pi.sub_apply]
  ring

#print axioms score_diff

end Colouring.Continuum.Residual.Arms.Swap.Lifting
