module

public import UnequalLaw
public import TreeCollapseLow

@[expose] public section


/-! E06 active strip. These estimates do not require a vanishing top
plateau. The ordinary estimate is valid for any intermediate cut. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Intermediate
open Colouring.Tree Removal ZPlateau
open Collapse (n Y bn byOut bbits)
variable {f : Rule} {w : I}

lemma active_product (h : Selected f) :
    ∀ᵐ p : I × I, H₀ f (lowerCut (flipOuter f)) p * max (Y f p - t f) 0 ≤ area (flipOuter f) := by
  let c := lowerCut (flipOuter f)
  filter_upwards [prior_response h.min h.meas,
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae (volume.ae_ne (0:I))]
    with p hp hx
  have hn : (0:I) < p.1 := lt_of_le_of_ne p.1.2.1 hx.symm
  have he : H₀ f c p = ∫ x in Iio c, bits f (x,p) := by
    rw [H₀,← integral_indicator measurableSet_Iic,← integral_indicator measurableSet_Iio]
    apply integral_congr_ae
    filter_upwards [volume.ae_ne c] with x hx
    simp [indicator,lt_iff_le_and_ne,hx]
  rw [he,← integral_mul_const]
  have hi := ((bbits h.meas).comp (measurable_id.prodMk (measurable_const (a:=p)))).int
  apply setIntegral_mono_on_ae (hi.mul_const _).integrableOn
    (width_int (flipOuter_meas h.meas) (flipOuter_alt h.alt)).integrableOn measurableSet_Iio
  filter_upwards [hp,width_range (flipOuter_meas h.meas) (flipOuter_alt h.alt)
    (flipOuter_minimal h.meas h.min)] with x he hv
  intro hl
  have hu := (hv hl).1
  simp only [id_eq]
  by_cases hg : f (x,p) = true
  · rw [show bits f (x,p) = 1 from indicator_of_mem (show (x,p) ∈ event f from hg) _,one_mul]
    refine max_le ?_ hu
    have hc : n f (x,p.1)+Y f p < 1 := he.mp hg
    have hw := Collapse.wR_below h.meas h.alt hn x
    rw [wR_eq] at hw
    unfold width t q
    linarith only [hc,hw]
  rw [show bits f (x,p) = 0 from indicator_of_notMem (show (x,p) ∉ event f from hg) _,zero_mul]
  exact hu

lemma active_cap (h : Selected f) (hw : 2*(w:ℝ) ≤ 1) :
    ∀ᵐ p : I × I, p ∈ traceStrip f w → Y f p ≤ 1-(w:ℝ) := by
  have hp := no_peak_of h.alt (h.response.mono (fun _ hx => hx.mp)) (s:=w) (by linarith)
  have he := PairStep.outward_mp.quasiMeasurePreserving.ae hp
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he] with p ha
  intro hs
  have hb : {z | (p.1,p.2,z) ∈ event f} ≤ᵐ[volume] Ioi w := by
    filter_upwards [ha] with z hz
    intro hg
    exact lt_of_not_ge (fun hl => hs.2.1.not_ge (hz hg hs.1 hl))
  rw [← tail_len w]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hb)

lemma capped {M H X B T : ℝ} (hm : 0 < M) (hh : H ≤ M) (hy : X-T ≤ M)
    (hp : H*max (X-T) 0 ≤ B) :
    H+X-2*T ≤ M-T+B/M := by
  have he := mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr (max_le hy hm.le))
  rw [← sub_le_iff_le_add',le_div_iff₀ hm]
  linarith only [he,hp,mul_le_mul_of_nonneg_left (le_max_left (X-T) 0) hm.le]

theorem ordinary (h : Selected f) (hw : 2*(w:ℝ) ≤ 1) (_ht : lowerCut (flipOuter f) ≤ w) :
    let M := max (1-(w:ℝ)-t f) (t f)
    active f (lowerCut (flipOuter f)) w ≤
      volume.real (traceStrip f w)*(M-t f+area (flipOuter f)/M) := by
  intro M
  have hm : 0 < M := (tpos h).trans_le (le_max_right _ _)
  let c := lowerCut (flipOuter f)
  rw [← smul_eq_mul,← setIntegral_const]
  apply setIntegral_mono_on_ae (((H_int h.meas c).add (byOut h.meas).int).sub
    (integrable_const _)).integrableOn (integrable_const _) (strip_meas h.alt _)
  filter_upwards [active_product h,active_cap h hw] with p hp hc
  intro hv
  exact capped hm ((H_upper h.meas c p).trans (le_max_right _ _))
    ((sub_le_sub_right (hc hv) _).trans (le_max_left _ _)) hp

end Colouring.Continuum.Intermediate
#print axioms Colouring.Continuum.Intermediate.ordinary
