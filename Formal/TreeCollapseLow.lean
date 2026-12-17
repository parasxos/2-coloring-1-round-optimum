module

public import TreeCollapseRows
public import SingleClass

@[expose] public section


/-! F03. Geometry of collisions and triples when both exterior ranks
are below the smaller cut. The initial class uses a density, avoiding
any choice of an exceptional representative. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Collapse
open Colouring.Tree

abbrev t (f : Rule) := lowerCut (flipOuter f)
abbrev q (f : Rule) := lowerCut f

def start (s : I) := (Iio s).indicator (1:I → ℝ)
def shift (s u : I) (x : I) := ((u:ℝ)/s)*start s x-start u x

lemma bstart (s : I) : Bounded (start s) := Bounded.one.indicator measurableSet_Iio
lemma bshift (s u : I) : Bounded (shift s u) :=
  ((Bounded.const _).mul (bstart s)).sub (bstart u)

lemma start_mem {s x : I} (hx : x < s) : start s x = 1 :=
  indicator_of_mem (show x ∈ Iio s from hx) _

lemma start_out {s x : I} (hx : s ≤ x) : start s x = 0 :=
  indicator_of_notMem (show x ∉ Iio s from hx.not_gt) _

lemma start_val (s : I) : (∫ x, start s x) = (s:ℝ) :=
  (integral_indicator_one measurableSet_Iio).trans (massIio s)

variable {s u : I}
lemma shift_zero (hs : 0 < s) : (∫ x, shift s u x) = 0 := by
  unfold shift
  rw [integral_sub ((bstart s).int.const_mul _) (bstart u).int,integral_const_mul,
    start_val,start_val,div_mul_cancel₀ _ (show (0:ℝ) < s from hs).ne',sub_self]

lemma shift_out (hs : s ≤ u) {x : I} (hx : u ≤ x) : shift s u x = 0 := by
  rw [shift,start_out hx,start_out (hs.trans hx),mul_zero,sub_zero]

lemma shift_nonneg (hs : s ≤ u) (x : I) : 0 ≤ W (shift s u) x := by
  rcases lt_or_ge x u with h|h
  · rw [W,shift,start_mem h,add_sub_cancel]
    refine mul_nonneg (div_nonneg u.2.1 s.2.1) ?_
    rcases lt_or_ge x s with hx|hx
    · rw [start_mem hx]; exact zero_le_one
    rw [start_out hx]
  rw [W,shift_out hs h,add_zero]
  exact zero_le_one

variable {f : Rule} {τ : ℝ}

lemma wL_below (hf : Measurable f) (ha : Alternating f) {i : I} (hi : 0 < i) (z : I) :
    wL f z ≤ Y f (i,z) := by
  have h : MeasurableSet {w | (z,w) ∈ leftLow f} :=
    (leftLow_meas hf ha).preimage (measurable_const.prodMk measurable_id)
  change (∫ w, ({w | (z,w) ∈ leftLow f} : Set I).indicator (1 : I → ℝ) w) ≤ _
  rw [integral_indicator_one h]
  exact measureReal_mono (μ := volume)
    (show {w | (z,w) ∈ leftLow f} ⊆ {w | (i,z,w) ∈ event f} from fun _ hw => hw.2 i hi)

lemma wR_below (hf : Measurable f) (ha : Alternating f) {i : I} (hi : 0 < i) (z : I) :
    wR f z ≤ n f (z,i) := wL_below (flipOuter_meas hf) (flipOuter_alt ha) hi z

lemma mono_length {i : I} {S : Set I} (h : ∀ z, i < z → z ∈ S) :
    1-(i:ℝ) ≤ volume.real S := by
  have e := measureReal_mono (μ := volume) (show Ioi i ⊆ S from h)
  rw [measureReal_def volume (Ioi i),unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr i.2.2)] at e
  exact e

lemma outside_zero (a : Onset τ f) :
    ∀ᵐ p : T, p.1 < t f → ∀ y, y < t f → f p = true → f (p.2.1,p.2.2,y) ≠ true := by
  filter_upwards [a.response,
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure (I × I)))).ae a.inner_caps.2,
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae
      ((Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae (volume.ae_ne (0:I)))]
    with p hp hx hi
  intro hl y hy he he'
  have hn := wR_below a.meas a.alt (lt_of_le_of_ne p.2.1.2.1 (Ne.symm hi)) p.1
  have hv := hx hl
  unfold width at hv
  rw [wR_eq] at hn
  have hd : 1-(y:ℝ) ≤ Y f p.2 := mono_length fun z hz =>
    Bool.le_iff_imp.mp (a.alt le_rfl le_rfl hz.le) he'
  have h : n f (p.1,p.2.1)+Y f p.2 < τ := hp.mp he
  linarith only [hn,hv,hd,h,show (y:ℝ) < t f from hy,
    show (t f:ℝ) ≤ q f from a.orient,a.lt]

lemma no_middle (a : Onset τ f) :
    ∀ᵐ p : T, p.1 < t f → p.2.2 < t f → f p = true → p.2.1 < t f := by
  filter_upwards [a.response] with p hp
  intro hx hy he
  by_contra! hi
  have hn : 1-(p.1:ℝ) ≤ n f (p.1,p.2.1) := mono_length fun z hz =>
    Bool.le_iff_imp.mp (a.alt hz.le (hx.le.trans hi) (hy.le.trans hi)) he
  have hd : 1-(p.2.2:ℝ) ≤ Y f p.2 := mono_length fun z hz =>
    Bool.le_iff_imp.mp (a.alt (hx.le.trans hi) (hy.le.trans hi) hz.le) he
  have h : n f (p.1,p.2.1)+Y f p.2 < τ := hp.mp he
  linarith only [hn,hd,h,show (p.1:ℝ) < t f from hx,show (p.2.2:ℝ) < t f from hy,
    show (t f:ℝ) ≤ q f from a.orient,a.cuts.2.2.2.2.1,a.lt]

lemma no_quartic (a : Onset τ f) (hs : s ≤ t f) :
    ∀ᵐ p : Tree.Quad, shift s (t f) p.1*shift s (t f) p.2.2.2*coll f p = 0 := by
  filter_upwards [left_projection.quasiMeasurePreserving.ae (outside_zero a)] with p hp
  rcases lt_or_ge p.1 (t f) with hx|hx
  · rcases lt_or_ge p.2.2.2 (t f) with hy|hy
    · by_cases e : left p ∈ event f
      · have e' : p.2 ∉ event f := hp hx _ hy e
        simp [coll,bits,e']
      simp [coll,bits,e]
    rw [shift_out hs hy,mul_zero,zero_mul]
  rw [shift_out hs hx,zero_mul,zero_mul]

end Colouring.Continuum.Collapse
