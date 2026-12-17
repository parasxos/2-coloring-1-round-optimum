module

public import Initial
public import StrictEqualRoot
public import StrictTerminalPair

@[expose] public section


/-! P12. Exact sections with at least two low inputs. The hypotheses
are symmetric between the two outer slots and do not require a terminal class. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

structure FlatLow (f : Rule) (s : I) : Prop where
  meas : Measurable f
  alt : Alternating f
  opt : Minimal 0 f
  pos : 0 < s
  leL : s ≤ lowerCut f
  leR : s ≤ lowerCut (flipOuter f)
  gap : (lowerCut f:ℝ)+(lowerCut (flipOuter f):ℝ) < 1
  cap : ∀ x : I, x < lowerCut f → (upperTrace f x:ℝ) ≤ 1 - (lowerCut (flipOuter f):ℝ)
  cap' : ∀ y : I, y < lowerCut (flipOuter f) → (upperTrace (flipOuter f) y:ℝ) ≤ 1-(lowerCut f:ℝ)
  flat : ∀ᵐ i, i<s → upperTrace f i = lowerCut f
  flat' : ∀ᵐ i, i<s → upperTrace (flipOuter f) i = lowerCut (flipOuter f)

namespace FlatLow
variable {f : Rule} {s : I} (h : FlatLow f s)
include h

theorem flip : FlatLow (flipOuter f) s :=
  ⟨flipOuter_meas h.meas,flipOuter_alt h.alt,flipOuter_minimal h.meas h.opt,h.pos,h.leR,h.leL,
    (add_comm _ _).trans_lt h.gap,h.cap',h.cap,h.flat',h.flat⟩

lemma trace {i : I} (hi : 0 < i) (hs : i < s) : upperTrace f i = lowerCut f := by
  obtain ⟨x,hx,hx',he⟩ := regular_between i.2.1 (show (i:ℝ) < s from hs) s.2.2 h.flat
  exact le_antisymm ((upperTrace_mono h.alt (show i ≤ x from hx.le)).trans_eq (he hx'))
    (lowerCut_le_upperTrace f hi)

theorem low_zero {x y : I} (hx : x < s) (hy : y < lowerCut f) : threshold f (x,y) = 0 := by
  have hr : ∀ᵐ p : T, f p = true ↔ incident f p < 1 := by
    simpa only [zero_div,sub_zero] using strict_response h.meas h.opt
  have he := low_sign h.meas h.alt hr
  rw [Measure.volume_eq_prod] at he
  obtain ⟨x',hx',hs,hu,hw,hv⟩ := regular_between x.2.1 (show (x:ℝ) < s from hx) s.2.2
    ((Measure.ae_ae_of_ae_prod he).and ((weight_bounds (flipOuter_meas h.meas)
      (flipOuter_alt h.alt) (flipOuter_minimal h.meas h.opt)).and h.flat'))
  obtain ⟨y',hy',hq,hm,hn⟩ := regular_between y.2.1 (show (y:ℝ) < lowerCut f from hy)
    (lowerCut f).2.2 (hu.and (weight_bounds h.meas h.alt h.opt))
  refine le_antisymm (le_of_not_gt fun hp => ?_) (threshold f _).2.1
  have hl : wL f y' + wR f x' < 1 := hm.mp (hp.trans_le (threshold_mono h.alt
    (show (x,y) ≤ (x',y') from ⟨hx'.le,hy'.le⟩)))
  rw [wR_eq,hn.2 hq,hw.2 (lt_of_lt_of_le (show x' < s from hs) h.leR),hv hs] at hl
  linarith only [hl,h.cap y' hq]

lemma low_bit {x i y : I} (hx : x < s) (hi : 0 < i) (hy : y < lowerCut f) :
    f (x,i,y) = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  exact (threshold_pos h.alt hi he).ne' (h.low_zero hx hy)

lemma low_full {x i y : I} (hx : 0 < x) (hi : i < s) (hy : lowerCut f < y) :
    f (x,i,y) = true := by
  obtain ⟨j,hj,hj',hu,hv⟩ := regular_between i.2.1 (show (i:ℝ)<s from hi) s.2.2
    ((weight_bounds h.meas h.alt h.opt).and h.flat)
  apply Bool.le_iff_imp.mp (h.alt le_rfl (show i ≤ j from hj.le) le_rfl)
  apply left_bit h.meas h.alt hx
  rw [hu.2 (lt_of_lt_of_le (show j < s from hj') h.leL),hv hj']
  exact sub_lt_sub_left (show (lowerCut f:ℝ) < y from hy) _

#print axioms low_bit
#print axioms low_full
end FlatLow
end Colouring.Continuum
