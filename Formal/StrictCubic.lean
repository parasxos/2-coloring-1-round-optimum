module

public import StrictClipped

@[expose] public section


/-! E06. Fubini converts the intermediate cubic to a cost on outer
pairs. The cost is zero if the center section has zero threshold. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Intermediate
open ZPlateau Removal
open Collapse (Bounded bbits)
variable {f : Rule} {w : I}

def occupied (f : Rule) (w : I) := {p : I × I | p.2 < w ∧ 0 < threshold f p}
def indicatorCost (f : Rule) (w : I) := (occupied f w).indicator (1 : I × I → ℝ)
def occupancy (f : Rule) (w : I) := ∫ p in lowRect f, indicatorCost f w p

lemma occupied_meas (hf : Measurable f) (w : I) : MeasurableSet (occupied f w) :=
  (measurableSet_lt measurable_snd measurable_const).inter
    (measurableSet_lt measurable_const (threshold_meas hf).subtype_val)

lemma cost_int (hf : Measurable f) (w : I) : Integrable (indicatorCost f w) volume :=
  (integrable_const _).indicator (occupied_meas hf w)

private def center (f : Rule) (w : I) (p : I × I) := ∫ b in Iic w, bits f (p.1,b,p.2)

private lemma center_int (hf : Measurable f) (w : I) : Integrable (center f w) volume := by
    have e : Integrable (fun p : (I × I) × I => bits f (p.1.1,p.2,p.1.2)) volume :=
      ((bbits hf).comp (by fun_prop)).int
    exact (e.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).integral_prod_left

private lemma swap_cubic (hf : Measurable f) (a w : I) :
    cubic f a w = ∫ p in Iio a ×ˢ Iio w, center f w p := by
  have hc := center_int hf w
  have hb : Integrable (fun p : I × I => ∫ z in Iic w, bits f (p.1,p.2,z)) volume := by
    have e : Integrable (fun p : (I × I) × I => bits f (p.1.1,p.1.2,p.2)) volume :=
      ((bbits hf).comp (by fun_prop)).int
    exact (e.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).integral_prod_left
  rw [cubic,Measure.volume_eq_prod (α:=I) (β:=I),setIntegral_prod _ hb.integrableOn,
    setIntegral_prod _ hc.integrableOn,integral_Iic_eq_integral_Iio]
  apply setIntegral_congr_fun measurableSet_Iio
  intro i _
  dsimp only
  rw [← integral_Iic_eq_integral_Iio (x:=w) (f:=fun y => center f w (i,y))]
  have he : Integrable (fun p : I × I => bits f (i,p)) volume :=
    ((bbits hf).comp (measurable_const.prodMk measurable_id)).int
  exact integral_integral_swap (f:=fun b y => bits f (i,b,y))
    (he.mono_measure (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self))

private lemma center_bound (h : Selected f) (p : I × I) (hp : p.2 < w) :
    center f w p ≤ (w:ℝ) * indicatorCost f w p := by
  have hi : Integrable (fun b => bits f (p.1,b,p.2)) volume := ((bbits h.meas).comp
    (measurable_const.prodMk (measurable_id.prodMk measurable_const))).int
  have e : center f w p ≤ ∫ _ in Iic w, indicatorCost f w p := by
    refine setIntegral_mono_on_ae hi.integrableOn (integrable_const _) measurableSet_Iic ?_
    filter_upwards [volume.ae_ne (0:I)] with b hb
    intro _
    by_cases hm : (p.1,b,p.2) ∈ event f
    · have l : p ∈ occupied f w := ⟨hp,threshold_pos h.alt
        (lt_of_le_of_ne b.2.1 (Ne.symm hb)) hm⟩
      rw [indicatorCost,indicator_of_mem l,Pi.one_apply]
      exact (bits_bounds f _).2
    rw [bits,indicator_of_notMem hm]
    exact (ind_bounds (occupied f w) p).1
  rwa [setIntegral_const,smul_eq_mul,int_len] at e

theorem cubic_bound (h : Selected f) (hw : w ≤ lowerCut f) :
    cubic f (lowerCut (flipOuter f)) w ≤ (w:ℝ)*occupancy f w := by
  let L := Iio (lowerCut (flipOuter f)) ×ˢ Iio w
  have he : L ∩ occupied f w = lowRect f ∩ occupied f w := by
    ext p
    exact ⟨fun h => ⟨⟨h.1.1,lt_of_lt_of_le h.1.2 hw⟩,h.2⟩,fun h => ⟨⟨h.1.1,h.2.1⟩,h.2⟩⟩
  have hx : (∫ p in L, indicatorCost f w p) = occupancy f w := by
    rw [occupancy,indicatorCost,setIntegral_indicator (occupied_meas h.meas w),
      setIntegral_indicator (occupied_meas h.meas w),he]
  have hi := center_int h.meas w
  rw [swap_cubic h.meas,← hx,← integral_const_mul]
  exact setIntegral_mono_on hi.integrableOn ((cost_int h.meas w).const_mul _).integrableOn
    (measurableSet_Iio.prod measurableSet_Iio) (fun p hp => center_bound h p hp.2)

#print axioms cubic_bound
end Colouring.Continuum.Intermediate
