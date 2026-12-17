module

public import TreeSegmentHigh
public import StrictTerminalRule
public import SharpMiddleProduct
public import TreeCharge

@[expose] public section


/-! W13. At every column whose upper trace is shortened by the
terminal replacement, the coefficient of the change in excess is
strictly positive. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.WeightedLayer.Segment
open ZPlateau Strip
variable {f g : Rule} {r : I} {δ Q:ℝ}

private def margin (f:Rule) (r x:I) := (Ioi r).indicator
    (fun z => tailWidth (flipOuter f) z * tailWidth f (reflectAbove r z)) x -
  inverseCost r (flipOuter f) x

private lemma margin_int (ha:Alternating f) (r:I) : Integrable (margin f r) volume := by
  apply Integrable.sub _ (inverseCost_int (flipOuter_alt ha) r)
  apply Integrable.indicator _ measurableSet_Ioi
  refine Integrable.of_bound ((tailWidth_meas (flipOuter_alt ha)).mul
    ((tailWidth_meas ha).comp (reflectAbove_meas r))).aestronglyMeasurable 1 ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (tailWidth_box _ _).1 (tailWidth_box _ _).1)]
  exact (mul_le_of_le_one_left (tailWidth_box _ _).1 (tailWidth_box _ _).2).trans (tailWidth_box _ _).2

private lemma margin_eq (ha:Alternating f) (r:I) :
    (∫ x,margin f r x) = excess f r+upperLoss r f := by
  have he := margin_int ha r
  have hw := inverseCost_int (flipOuter_alt ha) r
  have hh : Integrable ((Ioi r).indicator
      (fun z => tailWidth (flipOuter f) z * tailWidth f (reflectAbove r z))) volume := by
    simpa only [margin,Pi.add_def,sub_add_cancel] using he.add hw
  unfold margin
  rw [integral_sub hh hw,integral_indicator measurableSet_Ioi,←excess_flip ha]
  change upperProduct r (flipOuter f) - upperLoss r (flipOuter f) =
    upperProduct r (flipOuter f)-upperLoss r (flipOuter f)-upperLoss r f+upperLoss r f
  ring

private lemma reflect_ae (r:I) (h:∀ᵐ z,upperTrace g z=upperTrace f z) :
    ∀ᵐ z:I, r<z → upperTrace g (reflectAbove r z)=upperTrace f (reflectAbove r z) := by
  have hm := unitInterval.measurePreserving_symm.comp
    ((reflectLow_pres (unitInterval.symm r)).comp unitInterval.measurePreserving_symm)
  filter_upwards [hm.quasiMeasurePreserving.ae h,volume.ae_ne (1:I)] with z hz hn hr
  have hh : unitInterval.symm z ∈ Ioo (0:I) (unitInterval.symm r) := by
    change 0 < (1:ℝ)-z ∧ 1-(z:ℝ) < 1-(r:ℝ)
    exact ⟨sub_pos.mpr (show z<1 from lt_of_le_of_ne (show z≤1 from z.2.2) hn),
      sub_lt_sub_left (show (r:ℝ)<z from hr) 1⟩
  have he : unitInterval.symm (reflectLow (unitInterval.symm r) (unitInterval.symm z)) =
      reflectAbove r z := by
    apply Subtype.ext
    rw [unitInterval.coe_symm_eq,reflectLow_val hh,reflectAbove_val hr.le,
      unitInterval.coe_symm_eq,unitInterval.coe_symm_eq]
    ring
  rw [←he]
  exact hz

lemma invariant_loss (r:I) (h:∀ᵐ z,upperTrace g z=upperTrace f z) :
    upperLoss r g=upperLoss r f := by
  apply integral_congr_ae
  filter_upwards [h] with x hx
  have he : inverseTrace g x = inverseTrace f x :=
    measureReal_congr (h.mono fun _ hy => by simp [hy])
  rw [he,tailWidth,hx]; rfl

variable (d:Segment f r δ Q)
include d
lemma clamp_positive (hQ:Q<1+(r:ℝ)-t f) {z:I} (hz:z<resume f)
    (hu:resume f<upperTrace (flipOuter f) z) :
    r<z ∧ max (inverseTrace (flipOuter f) z-(r:ℝ)) 0 < tailWidth f (reflectAbove r z) := by
  obtain ⟨y,hy,hy',hh⟩ := choose_rank hu d.edge'
  have he : inverseTrace (flipOuter f) y ≤ (z:ℝ) :=
    le_of_not_gt fun h => hy'.not_ge (le_of_lt_inverseTrace (flipOuter_alt d.alt) h)
  have hl : 1-δ≤(z:ℝ) := by linarith only [hh hy,he]
  have hr : r<z := d.right.trans (d.room'.trans_le hl)
  have hv : reflectAbove r z<lowerCut f := by
    change (reflectAbove r z:ℝ)<q f
    rw [reflectAbove_val hr.le]
    linarith only [hl,d.short]
  have hi : inverseTrace (flipOuter f) z≤t f :=
    inverse_before (flipOuter_meas d.meas) (flipOuter_alt d.alt) d.response.flip d.stem' hz
  have ht : (r:ℝ)<t f := d.right
  refine ⟨hr,?_⟩
  rw [tailWidth]
  exact max_lt (by linarith only [d.low_bound hv,hQ,hi]) (by linarith only [d.low_bound hv,hQ,ht])

private lemma clamp_margins (hQ:Q<1+(r:ℝ)-t f)
    (hl:∀ᵐ z,upperTrace g z=upperTrace f z)
    (hr:∀ᵐ z,upperTrace (flipOuter g) z=Terminal.clampAt (resume f) (upperTrace (flipOuter f) z)) :
    ∀ᵐ z, margin f r z≤ margin g r z ∧
      (margin g r z=margin f r z → z<resume f → upperTrace (flipOuter f) z≤resume f) := by
  filter_upwards [hr,reflect_ae r hl,volume.ae_ne (resume f)] with z hz ht hn
  rcases hn.lt_or_gt with hx|hx
  · have hh : upperTrace (flipOuter f) z≠1 := (upper_before_cut (flipOuter_alt d.alt)
      (show (z:ℝ)<upperCut (flipOuter f) by rw [d.edge_len];exact hx)).ne
    have hi : inverseTrace (flipOuter g) z = inverseTrace (flipOuter f) z := by
      apply measureReal_congr
      filter_upwards [hr] with y hy
      simp only [hy,Terminal.clampAt]
      split
      · simp_all only [not_le.mpr (hx.trans d.m_lt)]
      simp only [min_le_iff,hx.not_ge,or_false]
    rw [Terminal.clampAt,ite_eq_right hh] at hz
    rcases le_or_gt (upperTrace (flipOuter f) z) (resume f) with hu|hu
    · rw [min_eq_left hu] at hz
      have hw : margin g r z=margin f r z := by
        unfold margin inverseCost tailWidth
        by_cases he : z∈Ioi r
        · rw [indicator_of_mem he,indicator_of_mem he,hz,ht he,hi]
        rw [indicator_of_notMem he,indicator_of_notMem he,hz,hi]
      exact ⟨hw.ge,fun _ _ => hu⟩
    rw [min_eq_right hu.le] at hz
    obtain ⟨hp,hp'⟩ := d.clamp_positive hQ hx hu
    have hw : margin f r z< margin g r z := by
      have hw : tailWidth (flipOuter f) z<tailWidth (flipOuter g) z :=
        sub_lt_sub_left (show (upperTrace (flipOuter g) z:ℝ)<upperTrace (flipOuter f) z from hz.trans_lt hu) 1
      have he : z∈Ioi r := hp
      have ht' : tailWidth g (reflectAbove r z)=tailWidth f (reflectAbove r z) := by
        rw [tailWidth,ht hp];rfl
      unfold margin inverseCost
      rw [indicator_of_mem he,indicator_of_mem he,ht',hi]
      linarith only [mul_pos (sub_pos.mpr hw) (sub_pos.mpr hp')]
    exact ⟨hw.le,fun h => False.elim (hw.ne h.symm)⟩
  have hh := upper_after_cut (flipOuter_alt d.alt) (x:=z) (d.edge_len.trans_lt hx)
  rw [hh,Terminal.clampAt,ite_eq_left rfl] at hz
  have hw : margin g r z=margin f r z := by
    have he : z∈Ioi r := d.right.trans (d.tm.trans hx)
    simp only [margin,inverseCost,indicator_of_mem he,tailWidth,hz,hh,show ((1:I):ℝ)=1 from rfl,
      sub_self,zero_mul]
  exact ⟨hw.ge,fun _ h => False.elim (hx.not_gt h)⟩

theorem trace_cap (hQ:Q<1+(r:ℝ)-t f) (ha:Alternating g)
    (hl:∀ᵐ z,upperTrace g z=upperTrace f z)
    (hr:∀ᵐ z,upperTrace (flipOuter g) z=Terminal.clampAt (resume f) (upperTrace (flipOuter f) z))
    (he:excess g r=excess f r) :
    ∀ᵐ z,z<resume f → upperTrace (flipOuter f) z≤resume f := by
  have hh := d.clamp_margins hQ hl hr
  have hm := integral_eq_zero_iff_of_nonneg_ae (hh.mono (fun _ hx => sub_nonneg.mpr hx.1))
    ((margin_int ha r).sub (margin_int d.alt r))
  have hz := hm.mp (by rw [integral_sub (margin_int ha r) (margin_int d.alt r),margin_eq ha,
    margin_eq d.alt,he,invariant_loss r hl,sub_self])
  filter_upwards [hh,hz] with x hx hy
  exact hx.2 (sub_eq_zero.mp hy)

#print axioms trace_cap
end Colouring.Continuum.WeightedLayer.Segment
