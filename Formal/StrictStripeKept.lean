module

public import StrictStripeWindow
public import StrictStripeFloor

@[expose] public section


/-! A03. Restrict the ordered outgoing charge to the triangle. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Stripe
open Collapse (Bounded bbits)
open Hessian Child
variable {f : Rule} {q w v b y : I}

lemma kept_cover (hf : Measurable f) (ha : Alternating f)
    (hw : w≤q) (hv : q≤v) (hd : D f b y ≤ 1-(w:ℝ)) :
    D f b y-((q:ℝ)-w)+(v:ℝ)-1 ≤ kept f b y v + missed f q y v := by
  let A (z : I) := W f b y z
  let B (z : I) := W f y z v
  have ia : Bounded A := (bbits hf).comp (by fun_prop)
  have ib : Bounded B := (bbits hf).comp (by fun_prop)
  have im := ((Bounded.const 1).sub ib).indicator (measurableSet_Ioc (a:=q) (b:=v))
  have ii := Bounded.one.indicator (measurableSet_Ioc (a:=w) (b:=q))
  have ij := Bounded.one.indicator (measurableSet_Ioi (a:=v))
  have he : (∫ z, A z) ≤ ∫ z, A z*B z + (Ioc q v).indicator (fun z => 1-B z) z +
      (Ioc w q).indicator (1:I → ℝ) z + (Ioi v).indicator (1:I → ℝ) z := by
    refine integral_mono_ae ia.int ((((ia.mul ib).add im).add ii).add ij).int ?_
    filter_upwards [volume.ae_ne w] with z hz
    have hu : A z = 0 ∨ A z = 1 := bitW _ _
    have hu' : B z = 0 ∨ B z = 1 := bitW _ _
    by_cases h : v < z
    · rw [indicator_of_mem (show z∈Ioi v from h),
        indicator_of_notMem (show z∉Ioc q v from fun e => h.not_ge e.2),
        indicator_of_notMem (show z∉Ioc w q from fun e => h.not_ge (e.2.trans hv))]
      rcases hu with e|e <;> rcases hu' with e'|e' <;> simp [e,e']
    rw [indicator_of_notMem (show z∉Ioi v from h)]
    by_cases h' : q < z
    · rw [indicator_of_mem (show z∈Ioc q v from ⟨h',le_of_not_gt h⟩),
        indicator_of_notMem (show z∉Ioc w q from fun e => h'.not_ge e.2)]
      rcases hu with e|e <;> rcases hu' with e'|e' <;> simp [e,e']
    rw [indicator_of_notMem (show z∉Ioc q v from fun e => h' e.1)]
    rcases lt_or_gt_of_ne hz with h₀|h₀
    · have h₁ : A z = 0 := by
        apply W_zero
        intro he
        have h₂ : 1-(z:ℝ) ≤ D f b y := outDeg_lower ha (h₀.trans_le w.2.2) he
        exact (sub_lt_sub_left (show (z:ℝ)<w from h₀) 1).not_ge (h₂.trans hd)
      rw [indicator_of_notMem (show z∉Ioc w q from fun e => h₀.not_gt e.1)]
      simp [h₁]
    rw [indicator_of_mem (show z∈Ioc w q from ⟨h₀,le_of_not_gt h'⟩)]
    rcases hu with e|e <;> rcases hu' with e'|e' <;> simp [e,e']
  erw [integral_add (((ia.mul ib).add im).add ii).int ij.int,
    integral_add ((ia.mul ib).add im).int ii.int,integral_add (ia.mul ib).int im.int,
    integral_indicator_one measurableSet_Ioi,integral_indicator_one measurableSet_Ioc,
    strip_mass hw,integral_indicator measurableSet_Ioc,
    measureReal_def volume (Ioi v),unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr v.2.2)] at he
  change (∫ z, W f b y z) ≤ kept f b y v + missed f q y v + ((q:ℝ)-w) + (1-(v:ℝ)) at he
  rw [D_integral hf] at he
  linarith only [he]

def balance (f : Rule) (q w b y v : I) :=
  D f b y-((q:ℝ)-w)+(v:ℝ)-1 - kept f b y v - 10*paid f w y v - 3.7*toll v - 0.0188

lemma balance_bound (hf : Measurable f) (ha : Alternating f) (hq : q<1)
    (hw : 0.365 < (w:ℝ)) (hwq : w ≤ q) (hq' : (q:ℝ)<0.375)
    (hu : ∀ x, x<q → (upperTrace (flipOuter f) x:ℝ) ≤ 1 - (w:ℝ)) (hd : D f b y ≤ 1-(w:ℝ))
    {t : I} (ht : t<1) (hv : 0.7 ≤ (rank hq t:ℝ)) :
    balance f q w b y (rank hq t) ≤ 730*penalty f hq t := by
  have hv' : q≤rank hq t := show (q:ℝ)≤rank hq t by linarith only [hq',hv]
  have h₁ := kept_cover hf ha hwq hv' hd
  have h₂ := floor_bound hf ha hq hw hwq hq' ht hv (paid_pos f w y _)
    (missed_le hf hv' y) (missed_price hf ha hu (by linarith only [hw,hv]) y)
  unfold balance
  linarith only [h₁,h₂]

#print axioms balance_bound
end Colouring.Continuum.Stripe
