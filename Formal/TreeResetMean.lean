module

public import TreeReset

@[expose] public section


/-! F04. The added and removed words in the simultaneous reset belong
to disjoint cylinders. Their mass difference is the exact gain factor. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Collapse
open Colouring.Tree

variable {f : Rule} {s : I} {τ : ℝ}

def interval (f : Rule) := (Ico (t f) (q f)).indicator (1 : I → ℝ)
def stripBit (f : Rule) := (strip f).indicator (1 : I × I → ℝ)

lemma reset_mean_ae (a : Onset τ f) (hs : (s:ℝ) = 1-τ) (α : ℝ) :
    let w := lowWeight f s α
    let l := low f s α
    ∀ᵐ p : T, power₃ w p * bits (reset f s) p - power₃ w p * bits f p =
      l p.1*(l p.2.1*interval f p.2.2) - l p.1*stripBit f p.2 := by
  intro w l
  have st := t_above a hs
  have wlow (x : I) (hx : x < s) : w x = l x := by
    change lowWeight f s α x = _
    rw [weight_split,old_out (lt_trans hx st),zero_add]
  have whigh (x : I) (hx : t f ≤ x) : w x = 1 := lowWeight_high a hs α hx
  filter_upwards [pre_reset a hs α,first_action a hs] with p hp hf
  by_cases h : p.2 ∈ resetSet f s
  · have hb : p.2 ∉ strip f := fun e => (lt_trans h.1 st).not_ge e.1
    have e : w p.1-w p.1*bits f p = l p.1 := by
      by_cases hw : w p.1 = 0
      · have hl : l p.1 = 0 := by
          by_cases h₁ : p.1 < s
          · exact (wlow _ h₁).symm.trans hw
          exact low_out f α (le_of_not_gt h₁)
        rw [hw,hl,zero_mul,sub_zero]
      rw [hp hw h.1 h.2.2]
      rcases lt_or_ge p.1 s with h₁|h₁
      · rw [wlow _ h₁,old_out (lt_trans h₁ st),mul_zero,sub_zero]
      have h₂ : t f ≤ p.1 := (support_old (show lowWeight f s α p.1 ≠ 0 from hw)).resolve_left h₁.not_gt
      rw [old_mem h₂,mul_one,sub_self]
      exact (low_out f α h₁).symm
    rw [reset_one h,power₃,wlow _ h.1,whigh _ h.2.1,
      interval,indicator_of_mem h.2,stripBit,indicator_of_notMem hb,Pi.one_apply]
    linear_combination l p.2.1 * e
  have hz : l p.2.1*interval f p.2.2 = 0 := by
    rcases lt_or_ge p.2.1 s with hi|hi
    · have he : p.2.2 ∉ Ico (t f) (q f) := fun he => h ⟨hi,he⟩
      rw [interval,indicator_of_notMem he,mul_zero]
    exact mul_eq_zero_of_left (low_out f _ hi) _
  rw [hz,mul_zero]
  by_cases h' : (p.1,p.2.1) ∈ resetSet f s
  · rw [reset_zero a hs h',mul_zero,power₃,wlow _ h'.1,whigh _ h'.2.1]
    have hi : 0 < p.2.1 := (s_pos a hs).trans_le (st.le.trans h'.2.1)
    have hq : q f ≤ upperTrace f p.2.1 := lowerCut_le_upperTrace f hi
    by_cases he : p ∈ event f
    · have hy := ((hf h'.1).mp he).2
      have hb : p.2 ∈ strip f := ⟨h'.2.1,h'.2.2,hq.trans_lt hy,hy⟩
      rw [stripBit,indicator_of_mem hb,bits,indicator_of_mem he,Pi.one_apply,Pi.one_apply,
        whigh _ (le_trans a.orient (hq.trans hy.le))]
      ring
    have hb : p.2 ∉ strip f := fun e => he ((hf h'.1).mpr ⟨h'.2.2,e.2.2.2⟩)
    rw [stripBit,indicator_of_notMem hb,bits,indicator_of_notMem he,mul_zero,mul_zero]
  rw [reset_other h h',sub_self]
  by_cases hx : p.1 < s
  · have hb : p.2 ∉ strip f := fun e => h' ⟨hx,e.1,e.2.1⟩
    rw [stripBit,indicator_of_notMem hb,mul_zero,sub_zero]
  have he : l p.1 = 0 := low_out f _ (le_of_not_gt hx)
  rw [he,zero_mul,sub_zero]

def massDiff (f : Rule) (α : ℝ) :=
  ((t f:ℝ)+α)*(α*((q f:ℝ)-t f) - ((1-(q f:ℝ)-t f)*((q f:ℝ)-t f)-(area f-commonArea f)))

lemma reset_mean (a : Onset τ f) (hs : (s:ℝ) = 1-τ) (α : ℝ) :
    (∫ p, power₃ (lowWeight f s α) p * bits (reset f s) p) - lowMean f s α = massDiff f α := by
  have b := bpower₃ (bLowWeight f s α)
  have il := blow f s α
  have iv : Bounded (interval f) := Bounded.one.indicator measurableSet_Ico
  have ir : Bounded (stripBit f) := Bounded.one.indicator (strip_meas a.alt)
  have i₁ : Bounded (fun p : T => low f s α p.1*(low f s α p.2.1*interval f p.2.2)) :=
    (il.comp measurable_fst).mul ((il.comp measurable_snd.fst).mul (iv.comp measurable_snd.snd))
  have i₂ : Bounded (fun p : T => low f s α p.1*stripBit f p.2) :=
    (il.comp measurable_fst).mul (ir.comp measurable_snd)
  rw [lowMean,← integral_sub (b.mul (bbits (reset_meas a.meas s))).int
    (b.mul (bbits a.meas)).int,integral_congr_ae (reset_mean_ae a hs α),
    integral_sub i₁.int i₂.int,Measure.volume_eq_prod,
    integral_prod_mul (low f s α) (fun p : I × I => low f s α p.1*interval f p.2),
    integral_prod_mul (low f s α) (stripBit f)]
  have he : (∫ p, stripBit f p) = volume.real (strip f) := integral_indicator_one (strip_meas a.alt)
  have he' : (∫ x, interval f x) = volume.real (Ico (t f) (q f)) :=
    integral_indicator_one measurableSet_Ico
  rw [he,strip_area a,Measure.volume_eq_prod,integral_prod_mul (low f s α) (interval f),
    he',len_strip a,low_mass a hs,massDiff]
  ring

end Colouring.Continuum.Collapse
#print axioms Colouring.Continuum.Collapse.reset_mean
