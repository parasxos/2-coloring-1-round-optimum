module

public import SharpChildOrient
public import SharpChildAdjustment
public import TreeWeightedPairTrial
public import StrictAxesFinal

@[expose] public section


/-! W11. Under a null upper plateau, both upper tails vanish after
their respective cut. Consequently the nonnegative upper correction
must vanish, and the two ordered limits give the first axis equation. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large WeightedLayer Localize
variable {f g h : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

private lemma zero_after (ha:Alternating f) (he:∀ᵐ x:I,lowerCut f<x → upperTrace f x=1)
    {x:I} (hx:lowerCut f<x) : tailWidth f x=0 := by
  obtain ⟨y,hy,hy',hh⟩ := choose_rank hx he
  have hc : upperTrace f x=1 := le_antisymm (upperTrace f x).2.2
    ((hh hy).symm.trans_le (upperTrace_mono ha hy'.le))
  simp [tailWidth,hc]

private lemma nonpos (ha:Alternating f) (r:I) (hq:q f+t f<1)
    (he:∀ᵐ x:I,lowerCut f<x → upperTrace f x=1)
    (hh:∀ᵐ x:I,lowerCut (flipOuter f)<x → upperTrace (flipOuter f) x=1) :
    WeightedLayer.excess f r≤0 := by
  have h₀ : upperProduct r f=0 := by
    refine integral_eq_zero_of_ae ?_
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    by_cases h : lowerCut f<x
    · rw [zero_after ha he h,zero_mul,Pi.zero_apply] <;> try simp
    have hu : lowerCut (flipOuter f)<reflectAbove r x := by
      change t f<(reflectAbove r x:ℝ)
      rw [reflectAbove_val (le_of_lt hx)]
      linarith only [hq,r.2.1,show (x:ℝ)≤q f from le_of_not_gt h]
    rw [zero_after (flipOuter_alt ha) hh hu,mul_zero,Pi.zero_apply]
  have hw (k:Rule) : 0≤upperLoss r k :=
    integral_nonneg fun _ => mul_nonneg (tailWidth_box _ _).1 (le_max_right _ _)
  unfold WeightedLayer.excess
  linarith only [h₀,hw f,hw (flipOuter f)]

include a b c
theorem null_axes (hn:volume (Action.hiC (residual g l))=0) :
    (1-leftWidth g l-rightWidth g l)*(rightWidth g l+z g-leftWidth g l)=costA g l-costB g l ∧
    (parent f g h l).slack=0 ∧
    (∀ᵐ x:I,lowerCut (residual g l)<x → upperTrace (residual g l) x=1) ∧
    (∀ᵐ x:I,lowerCut (flipOuter (residual g l))<x → upperTrace (flipOuter (residual g l)) x=1) := by
  obtain ⟨r,hp,hr,ht⟩ := transport a b c
  have he := parameters a b c
  have hd : 0<dil g l := div_pos (sub_pos.mpr (child_gap a c.blocks).1) (upos a.term.sel)
  obtain ⟨hl,hu,hz⟩ := shifted a b c hr
  have hra : r<lowerCut (residual g l) := show (r:ℝ)<q (residual g l) from
    sub_pos.mp (pos_of_mul_pos_right (hu.trans_gt he.jp) hd.le)
  have hrb : r<lowerCut (flipOuter (residual g l)) := show (r:ℝ)<t (residual g l) from
    sub_pos.mp (pos_of_mul_pos_right (hl.trans_gt (by linarith only [he.fmin])) hd.le)
  have hs := cut_sum a b c
  obtain ⟨hi,hj,hk⟩ := axis_identity ht.meas ht.alt ht.response (stem_forward a b c hr)
    (stem_reverse a b c hr) hp hra hrb hs (high_test a b c hr) (high_reverse a b c hr) hn
  refine ⟨?_,?_,hj,hk⟩
  · obtain ⟨hA,hB⟩ := rise_lengths a b c hp hr
    rw [←hA,←hB,←mul_sub,←hi]
    rw [show 1-leftWidth g l-rightWidth g l=
      dil g l*(1+(r:ℝ)-q (residual g l)-t (residual g l)) by linarith only [hz,hu,hl],
      show rightWidth g l+z g-leftWidth g l=
      dil g l*(q (residual g l)-t (residual g l)) by linarith only [hu,hl]]
    ring
  rw [←ht.exact]
  exact le_antisymm (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ht.apos.le 3)
    (nonpos ht.alt r hs hj hk)) ht.nonneg

#print axioms null_axes
end Colouring.Continuum.Residual.Arms.Swap
