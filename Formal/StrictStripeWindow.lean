module

public import StrictStripeCentral

@[expose] public section


/-! A03. The final triangle in the ordinary coordinates. Every missed
point pays either the marked price or a central omission. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Stripe
open Collapse (Bounded bbits)
open Hessian
variable {f : Rule} {q w v : I}

def missed (f : Rule) (q y v : I) := ∫ z in Ioc q v, 1-W f y z v
def paid (f : Rule) (w y v : I) := ∫ z, profit f y w (z,v)
def kept (f : Rule) (b y v : I) := ∫ z, W f b y z * W f y z v

lemma paid_bd (hf : Measurable f) (w y : I) : Bounded (paid f w y) :=
  ((profit_bd hf y w).comp measurable_swap).row
lemma kept_bd (hf : Measurable f) (b y : I) : Bounded (kept f b y) :=
  (Bounded.mul (g:=fun p : Pair => W f b y p.2) (h:=fun p => W f y p.2 p.1)
    ((bbits hf).comp (by fun_prop)) ((bbits hf).comp (by fun_prop))).row

lemma paid_pos (f : Rule) (w y v : I) : 0 ≤ paid f w y v :=
  integral_nonneg fun _ => profit_nonneg _ _ _ _
lemma kept_pos (f : Rule) (b y v : I) : 0 ≤ kept f b y v :=
  integral_nonneg fun _ => mul_nonneg (bits_bounds _ _).1 (bits_bounds _ _).1

lemma kept_charge (hf : Measurable f) (b y : I) : (∫ v, kept f b y v) = charge f b y := by
  have he : Bounded (fun p : Pair => W f b y p.2 * W f y p.2 p.1) :=
    ((bbits hf).comp (by fun_prop)).mul ((bbits hf).comp (by fun_prop))
  unfold kept
  rw [integral_integral_swap he.int]
  simp only [integral_const_mul,D_integral hf]
  rfl

lemma strip_mass (h : q ≤ v) : volume.real (Ioc q v) = (v:ℝ)-q := by
  rw [measureReal_def,unitInterval.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr h)]

lemma degree_cap (hf : Measurable f) (ha : Alternating f)
    (hu : ∀ x, x<q → (upperTrace (flipOuter f) x:ℝ) ≤ 1 - (w:ℝ))
    (hv : 1-(w:ℝ) < (v:ℝ)) {z : I} (hz : z < 1) :
    D f z v ≤ coreRow f q v z + (1-(v:ℝ)) := by
  have iw : Bounded (fun x => W f z v x) := (bbits hf).comp (by fun_prop)
  have he : (∫ x, (Ioi v).indicator (1 : I → ℝ) x) = 1-(v:ℝ) := by
    rw [integral_indicator_one measurableSet_Ioi,measureReal_def,unitInterval.volume_Ioi,
      ENNReal.toReal_ofReal (sub_nonneg.mpr v.2.2)]
  erw [← D_integral hf,coreRow,← integral_indicator measurableSet_Ioc,← he,
    ← integral_add (iw.int.indicator measurableSet_Ioc)
      ((integrable_const (1:ℝ)).indicator measurableSet_Ioi)]
  apply integral_mono_ae iw.int ((iw.int.indicator measurableSet_Ioc).add
    ((integrable_const _).indicator measurableSet_Ioi))
  filter_upwards [volume.ae_ne q] with x hx
  simp only [Pi.add_apply]
  by_cases h : v < x
  · rw [indicator_of_mem (show x ∈ Ioi v from h),
      indicator_of_notMem (show x ∉ Ioc q v from fun e => h.not_ge e.2),zero_add]
    exact (bits_bounds _ _).2
  rw [indicator_of_notMem (show x ∉ Ioi v from h),add_zero]
  rcases lt_or_gt_of_ne hx with h'|h'
  · rw [indicator_of_notMem (show x ∉ Ioc q v from fun e => h'.not_gt e.1)]
    apply le_of_eq
    apply W_zero
    intro ht
    have hh : v ≤ upperTrace (flipOuter f) x :=
      (threshold_of_bit (flipOuter_alt ha) (show flipOuter f (x,v,z) = true from ht)).trans (threshold_le_upperTrace _ _ hz)
    exact hv.not_ge (le_trans hh (hu x h'))
  rw [indicator_of_mem (show x ∈ Ioc q v from ⟨h',le_of_not_gt h⟩)]

lemma missed_le (hf : Measurable f) (h : q ≤ v) (y : I) :
    missed f q y v ≤ (v:ℝ)-q := by
  have iw : Bounded (fun z => W f y z v) := (bbits hf).comp (by fun_prop)
  rw [missed,integral_sub (integrable_const _) iw.int.integrableOn,
    setIntegral_const,smul_eq_mul,strip_mass h,mul_one]
  exact sub_le_self _ (integral_nonneg (fun _ => (bits_bounds f _).1))

lemma missed_price (hf : Measurable f) (ha : Alternating f)
    (hu : ∀ x, x<q → (upperTrace (flipOuter f) x:ℝ) ≤ 1 - (w:ℝ))
    (hv : 1-(w:ℝ) < (v:ℝ)) (y : I) :
    ((w:ℝ)+v-1)*missed f q y v-paid f w y v ≤ central f q v := by
  have ip : Bounded (fun z => profit f y w (z,v)) :=
    (profit_bd hf y w).comp (measurable_id.prodMk measurable_const)
  have iw : Bounded (fun z => W f y z v) := (bbits hf).comp (by fun_prop)
  have ic := coreRow_bd hf q v
  have h₀ : (∫ z in Ioc q v, profit f y w (z,v)) ≤ paid f w y v :=
    setIntegral_le_integral ip.int (Eventually.of_forall fun _ => profit_nonneg _ _ _ _)
  refine (sub_le_sub_left h₀ _).trans ?_
  rw [missed,← integral_const_mul,← integral_sub
    (((Bounded.const 1).sub iw).int.const_mul _).integrableOn ip.int.integrableOn]
  apply setIntegral_mono_on_ae (((((Bounded.const 1).sub iw).int.const_mul _).sub ip.int).integrableOn)
    ic.int.integrableOn measurableSet_Ioc
  filter_upwards [volume.ae_ne (1:I)] with z hz _
  have hg := degree_cap hf ha hu hv (lt_of_le_of_ne z.2.2 hz)
  have hn : 0 ≤ coreRow f q v z := integral_nonneg fun _ => (bits_bounds f _).1
  simp only [Pi.sub_apply,profit,left]
  rcases (show W f y z v=0 ∨ W f y z v=1 from bitW _ _) with e|e
  · rw [e]
    linarith only [hg,le_max_left ((w:ℝ)-D f z v) 0]
  rw [e]
  linarith only [hn]

#print axioms missed_price
end Colouring.Continuum.Stripe
