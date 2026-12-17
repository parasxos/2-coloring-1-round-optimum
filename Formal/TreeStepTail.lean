module

public import TreeStepFirst

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip
open Hessian (W N D W_true W_false)
open WeightedLayer (Guard Stable plateauRank plateauLength TerminalData)
open Collapse (Bounded bbits)
open Colouring.Tree (weight)
variable {f:Rule} {r x y : I}

open Mark (nextW)
open Lift (mass_upper)
variable {S T₁ T₂:Set I} {k:ℝ}

abbrev start (f:Rule):I :=plateauRank f
abbrev top (f:Rule):I :=plateauRank (flipOuter f)
abbrev floor (f:Rule):=1-t f
abbrev span (f:Rule) (r:I):=t f-r
abbrev stop (f:Rule) (r:I):=floor f-span f r
abbrev rem (f:Rule) (r:I):=plateauLength (flipOuter f)-span f r
abbrev cut (f:Rule):=Ioi (endT f)


/-! The missing incoming mass at a terminal last argument. -/
def priceTail (f:Rule) (x:I) := ∫ z in cut f,(Ici (upperTrace f z)).indicator (1:I→ℝ) x

lemma priceTail_nonneg (f:Rule) (x:I) : 0≤priceTail f x :=
  integral_nonneg fun _=>indicator_nonneg (fun _ _=>zero_le_one) _

lemma tail_fiber (f:Rule) (x:I) :
    priceTail f x = ∫ z:I,({p:Pair|endT f<p.2 ∧ upperTrace f p.2≤p.1}).indicator (1:Pair→ℝ) (x,z) := by
  rw [priceTail,←integral_indicator (show MeasurableSet (cut f) from measurableSet_Ioi)]
  apply integral_congr_ae
  filter_upwards with z
  simp [indicator,cut,ite_and]

lemma tail_bd (ha:Alternating f) :
    Bounded (({p:Pair|endT f<p.2 ∧ upperTrace f p.2≤p.1}).indicator (1:Pair→ℝ)) :=
  Bounded.one.indicator ((measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le ((upperTrace_mono ha).measurable.subtype_val.comp measurable_snd) measurable_fst.subtype_val))

lemma priceTail_bd (ha:Alternating f) : Bounded (priceTail f) := by
  rw [funext (tail_fiber f)]
  exact (tail_bd ha).row

lemma tail_bound (ha:Alternating f) :
    (∫ x in cut f,priceTail f x)≤∫ y in cut f,tailWidth f y := by
  apply (setIntegral_le_integral (priceTail_bd ha).int
    (Eventually.of_forall (priceTail_nonneg f))).trans
  apply le_of_eq
  simp_rw [tail_fiber]
  erw [← integral_prod _ (tail_bd ha).int,integral_prod_symm _ (tail_bd ha).int,
    ←integral_indicator (show MeasurableSet (cut f) from measurableSet_Ioi)]
  apply integral_congr_ae
  filter_upwards with z
  by_cases h:endT f<z
  · rw [indicator_of_mem (show z∈cut f from h)]
    have he: volume.real (Ici (upperTrace f z))=tailWidth f z := by
      rw [measureReal_def,unitInterval.volume_Ici,ENNReal.toReal_ofReal
        (sub_nonneg.mpr (upperTrace f z).2.2)]
      rfl
    rw [← he,← integral_indicator_one measurableSet_Ici]
    apply integral_congr_ae
    filter_upwards with y
    simp [indicator,h]
  rw [indicator_of_notMem (show z∉cut f from h)]
  exact integral_eq_zero_of_ae (Eventually.of_forall fun _=>indicator_of_notMem
    (show (_,_)∉{p:Pair|endT f<p.2 ∧ upperTrace f p.2≤p.1} from fun hh=>h hh.1) _)

lemma late_zero (d:Swap.Ready f r) {z:I} (hz:start f<z) : upperTrace f z=1 :=
  upper_after_cut d.fit.alt (by rw [d.closed];exact hz)

lemma pay_bound (d:Swap.Ready f r) (ho:endT f<lowerCut f) {x:I} (hx:x<1) :
    priceTail f x ≤ (start f:ℝ)-t f := by
  have he:priceTail f x=volume.real (cut f ∩ {z:I|upperTrace f z≤x}) := by
    have hm:MeasurableSet {z:I|upperTrace f z≤x}:=
      measurableSet_le (upperTrace_mono d.fit.alt).measurable measurable_const
    rw [← integral_indicator_one ((show MeasurableSet (cut f) from measurableSet_Ioi).inter hm),
      priceTail,← integral_indicator (show MeasurableSet (cut f) from measurableSet_Ioi)]
    apply integral_congr_ae
    filter_upwards with z
    simp [indicator,ite_and]
  have hs : cut f ∩ {z:I|upperTrace f z≤x} ⊆ Ioc (endT f) (start f) := by
    rintro z ⟨hl,hu⟩
    exact ⟨hl,le_of_not_gt fun h=>hx.not_ge ((late_zero d h).symm.trans_le hu)⟩
  rw [he]
  refine (measureReal_mono hs).trans_eq ?_
  rw [measureReal_def,unitInterval.volume_Ioc,ENNReal.toReal_ofReal
    (sub_nonneg.mpr (ho.le.trans d.fit.left))]
  rfl

lemma tail_payment (d:Swap.Ready f r) (h:Pins f r) {P:ℝ}
    (hp:∀ᵐ z:I,lowerCut f<z → tailWidth f z≤P) :
    (∫ x in cut f,priceTail f x)≤
      (q f-t f)*(1-q f)-WeightedLayer.total f+((start f:ℝ)-q f)*P := by
  have ha:=d.fit.alt
  have hi:=tailWidth_int ha
  have he:(∫ z in Ioi (start f),tailWidth f z)=0 := by
    apply integral_eq_zero_of_ae
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with z hz
    rw [tailWidth,late_zero d hz]
    simp
  refine (tail_bound ha).trans ?_
  unfold cut
  rw [WeightedLayer.split_tail hi h.order.le,WeightedLayer.split_tail hi d.fit.left,he,add_zero]
  have hh:(∫ y in Ioo (endT f) (lowerCut f),tailWidth f y)=
      (q f-t f)*(1-q f)-WeightedLayer.total f := h.tail_eq
  rw [hh]
  apply add_le_add le_rfl
  have hc : (∫ _ in Ioo (lowerCut f) (start f),P) = ((start f:ℝ)-q f)*P := by
    rw [setIntegral_const,smul_eq_mul,massIoo d.fit.left];rfl
  rw [←hc]
  exact setIntegral_mono_on_ae hi.integrableOn (integrable_const _) measurableSet_Ioo
    (hp.mono fun _ h h' => h h'.1)

#print axioms tail_payment

end Colouring.Continuum.Residual.Arms.Step

