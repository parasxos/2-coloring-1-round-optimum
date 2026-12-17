module

public import TreeKernelLow
public import TreeEndTransfer

@[expose] public section


/-! Marginal integrals and adjacent charges for two terminal vertices. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Hessian
open ZPlateau

variable {f g : Rule} {e X s m x y : I}

lemma trace_total (ha : Alternating f) :
    (∫ i, traceCharge f i) = (aCut f)^2+upperExtra f := by
  let L := highRank f
  have he : (∫ i in Ioi L, traceCharge f i) = (aCut f)^2 := by
    have hh : (∫ _ in Ioi L, aCut f) = (aCut f)^2 := by
      rw [setIntegral_const,smul_eq_mul,measureReal_def,unitInterval.volume_Ioi,
        ENNReal.toReal_ofReal (sub_nonneg.mpr L.2.2),sq]
      rfl
    rw [← hh]
    apply setIntegral_congr_ae measurableSet_Ioi
    filter_upwards with i hi
    rw [traceCharge,upper_after_cut ha hi,max_eq_left]
    · rfl
    exact sub_nonneg.mpr (upperCut_box f).2
  rw [← he,add_comm]
  change _ = (∫ i in Iio L, traceCharge f i) + _
  have hh : Iio L =ᵐ[volume] Iic L := by
    filter_upwards [volume.ae_ne L] with x hx
    exact lt_iff_le_not_ge.trans ⟨And.left,fun h => ⟨h,fun h' => hx (le_antisymm h h')⟩⟩
  rw [Measure.restrict_congr_set hh,← compl_Iic,integral_add_compl measurableSet_Iic (traceCharge_int ha)]

lemma HighAt.integral (hy : HighAt f y) (hf : Measurable f) :
    (∫ p : I×I, W f p.1 p.2 y) = (∫ x, (upperTrace f x:ℝ)) ∧
    (∫ z, N f z y) = ∫ x, (upperTrace f x:ℝ) := by
  have hg := ((Collapse.bbits hf).comp
    (show Measurable (fun p : I×I => (p.1,p.2,y)) by fun_prop)).int
  rw [Measure.volume_eq_prod] at hg ⊢
  have he := hy.right
  rw [Measure.volume_eq_prod] at he
  have hh : (∫ x, ∫ z, W f x z y) = ∫ x, (upperTrace f x:ℝ) := by
    apply integral_congr_ae
    filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx
    rw [← massIio (upperTrace f x),← integral_indicator_one measurableSet_Iio]
    apply integral_congr_ae
    filter_upwards [hx] with z hz
    by_cases h : z < upperTrace f x
    · rw [W_one (hz.mpr h),indicator_of_mem (show z ∈ Iio (upperTrace f x) from h)]; rfl
    rw [W_zero (mt hz.mp h),indicator_of_notMem (show z ∉ Iio (upperTrace f x) from h)]
  rw [integral_prod (fun p : I×I => W f p.1 p.2 y) hg,hh]
  simp_rw [← N_integral hf]
  exact ⟨trivial,(integral_integral_swap (f:=fun i j => W f i j y) hg).symm.trans hh⟩

lemma high_charge (hx : HighAt (flipOuter f) y) (hf : Measurable f) (ha : Alternating f)
    (h : ∀ᵐ z, f (x,y,z) = true ↔ highRank (flipOuter f) < z) :
    charge f x y = (bCut f)^2+upperExtra (flipOuter f) := by
  let M := highRank (flipOuter f)
  have he : charge f x y = ∫ z in Ioi M, D f y z := by
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [h] with z hz
    by_cases h' : M < z
    · rw [W_one (hz.mpr h'),one_mul,indicator_of_mem (show z ∈ Ioi M from h')]
    rw [W_zero (mt hz.mp h'),zero_mul,indicator_of_notMem (show z ∉ Ioi M from h')]
  rw [he,show bCut f = aCut (flipOuter f) from rfl,← trace_total (flipOuter_alt ha)]
  simp_rw [← D_integral hf]
  have hi := ((Collapse.bbits hf).comp
    (show Measurable (fun p : I×I => (y,p.1,p.2)) by fun_prop)).int
  rw [Measure.volume_eq_prod] at hi
  rw [integral_integral_swap (f:=fun i j => W f y i j)
    (hi.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl))]
  have hh := hx.right
  rw [Measure.volume_eq_prod] at hh
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hh] with w hw
  have hp : (∫ z in Ioi M, W f y z w) =
      ∫ z, (Ioo M (upperTrace (flipOuter f) w)).indicator (1 : I→ℝ) z := by
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [hw] with z hz
    by_cases hm : M < z
    · rw [indicator_of_mem (show z ∈ Ioi M from hm)]
      by_cases hl : z < upperTrace (flipOuter f) w
      · rw [W_one (show f (y,z,w) = true from hz.mpr hl),
          indicator_of_mem (show z ∈ Ioo M (upperTrace (flipOuter f) w) from ⟨hm,hl⟩)]
        rfl
      rw [W_zero (show f (y,z,w) ≠ true from mt hz.mp hl),
        indicator_of_notMem (show z ∉ Ioo M (upperTrace (flipOuter f) w) from fun he => hl he.2)]
    rw [indicator_of_notMem (show z ∉ Ioi M from hm),
      indicator_of_notMem (show z ∉ Ioo M (upperTrace (flipOuter f) w) from fun he => hm he.1)]
  rw [hp,integral_indicator_one measurableSet_Ioo,measureReal_def,unitInterval.volume_Ioo,
    ENNReal.toReal_ofReal']
  rfl

end Colouring.Continuum.Hessian
