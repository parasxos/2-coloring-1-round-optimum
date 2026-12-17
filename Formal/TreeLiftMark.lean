module

public import TreeLiftParent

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

def mark (g:Rule) (l:I) (v:I→ℝ) (δ:ℝ) (z:I) :=
  (J g l).indicator (v ∘ back g l) z+δ*(Iio (small g)).indicator (1:I→ℝ) z

variable (hv:Bounded v) (δ:ℝ)
include hv
lemma bounded_mark (g:Rule) (l:I) : Bounded (mark g l v δ) :=
  ((hv.comp (back_meas _ _)).indicator measurableSet_Ioo).add
    ((Bounded.const _).mul (Bounded.one.indicator measurableSet_Iio))

include a c
lemma mark_map : ∀ᵐ z:I,mark g l v δ (ι g l z)=v z := by
  have hq:=(child_gap a c.blocks).1
  filter_upwards [ι_mem hq] with z hz
  have hn:ι g l z∉Iio (small g):=(a.term.sel.orient.trans_lt hz.1).not_gt
  rw [mark,indicator_of_mem hz,indicator_of_notMem hn,Function.comp_apply,back_ι hq hz,mul_zero,add_zero]

lemma mark_law (x:ℝ) : Law g l (weight (mark g l v δ) x) (weight v x) := by
  refine ⟨Split.bweight (bounded_mark hv δ g l) _,Split.bweight hv _,?_,?_⟩
  · intro z hz hn
    simp [weight,mark,indicator,hz,show z∉Iio (small g) from hn]
  filter_upwards [mark_map a c hv δ] with z hz
  rw [weight,hz,weight]

lemma mark_mass :
    (∫ z,mark g l v δ z)=Strip.L g l*(∫ z,v z)+δ*t g := by
  have hq:=(child_gap a c.blocks).1
  unfold mark
  erw [integral_add ((hv.comp (back_meas g l)).int.indicator measurableSet_Ioo)
    ((Bounded.one.indicator measurableSet_Iio).int.const_mul _),integral_const_mul,
    integral_indicator_one measurableSet_Iio,massIio,integral_indicator measurableSet_Ioo,
    ι_integral hq (hv.comp (back_meas g l))]
  congr 2
  apply integral_congr_ae
  filter_upwards [ι_mem hq] with z hz
  rw [back_ι hq hz]

omit a c in
lemma mass_weight (x:ℝ) : (∫ z,weight v x z)=1+x*(∫ z,v z) := by
  unfold weight
  rw [integral_add (integrable_const _) (hv.int.const_mul _),integral_const,probReal_univ,one_smul,
    integral_const_mul]

include b
theorem mark_trial (hr:Strip.L g l*(r:ℝ)=cRank g l) (hk:Measurable k)
    (hg:Guard (residual g l) k) (x:ℝ) :
    let τ:=1-(r:ℝ)+x*((∫ z,v z)-δ*t g/Strip.L g l)
    Split.value (patch g h l k) (weight (mark g l v δ) x)-Split.value h (weight (mark g l v δ) x) =
      Strip.L g l^4*(score k τ (weight v x)-score (residual g l) τ (weight v x)) := by
  apply trial a b c (mark_law a c hv δ x) hk hg
  rw [mass_weight hv,mass_weight (bounded_mark hv δ g l),mark_mass a c hv δ]
  have hp:0<Strip.L g l:=sub_pos.mpr (child_gap a c.blocks).1
  rw [mul_add,Swap.charge hr]
  field_simp
  ring

#print axioms mark_trial

end Colouring.Continuum.Residual.Arms.Swap.Lifting
