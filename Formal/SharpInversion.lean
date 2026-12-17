module

public import SharpBorder
public import LimitShell

@[expose] public section


/-!
C03. Below the lower cut, the upper trace is the complement of the
integrated left spectator. The argument also gives C05 for every low
first rank on the same full-measure family of pairs.
-/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

variable {f : Rule} {τ : ℝ}

theorem upperTrace_mono (ha : Alternating f) : Monotone (upperTrace f) := by
  intro i j hij
  exact iSup_mono fun z => iSup_mono fun _ =>
    threshold_mono ha (show (i,z) ≤ (j,z) from ⟨hij,le_rfl⟩)

theorem lowerCut_le_upperTrace (f : Rule) {i : I} (hi : 0 < i) :
    lowerCut f ≤ upperTrace f i := iInf_le_of_le i (iInf_le_of_le hi le_rfl)

theorem threshold_le_upperTrace (f : Rule) (i : I) {z : I} (hz : z < 1) :
    threshold f (i,z) ≤ upperTrace f i := le_iSup_of_le z (le_iSup_of_le hz le_rfl)

theorem threshold_of_bit (ha : Alternating f) {i y z : I} (h : f (i,y,z) = true) :
    y ≤ threshold f (i,z) := by
  have hs : Iic y ⊆ {j : I | f (i,j,z) = true} :=
    fun _ hj => Bool.le_iff_imp.mp (ha le_rfl hj le_rfl) h
  have he := measureReal_mono (μ := volume) hs
  rw [measureReal_def volume (Iic y),unitInterval.volume_Iic,ENNReal.toReal_ofReal y.2.1] at he
  exact he

theorem after_zero_above (ha : Alternating f) {i y : I} (hy : upperTrace f i < y) (x : I) :
    (mass (after f (x,i,y)):ℝ) = 0 := by
  have hs : {w | after f (x,i,y) w = true} ⊆ ({1} : Set I) := by
    intro w hw
    by_contra h'
    have hw' : w < 1 := lt_of_le_of_ne (show w ≤ (1:I) from w.2.2) h'
    exact hy.not_ge ((threshold_of_bit ha (show f (i,y,w) = true from hw)).trans
      (threshold_le_upperTrace _ _ hw'))
  have hh := measureReal_mono (μ := volume) hs
  rw [measureReal_def volume ({1} : Set I),measure_singleton,ENNReal.toReal_zero] at hh
  exact le_antisymm hh (mass (after f (x,i,y))).2.1

theorem prior_le_of_border (ha : Alternating f) (ht : 0 < τ) (hu : τ < 1)
    (hb : ∀ a b : I, (a:ℝ) < 1-τ → b < lowerCut f → threshold f (a,b) = 0)
    {i : I} (hi : i < lowerCut f) {x : I} (hx : 0 < x) (y : I) :
    (mass (prior f (x,i,y)) : ℝ) ≤ τ := by
  let d : I := ⟨1-τ,by linarith,by linarith⟩
  have hs : {w | prior f (x,i,y) w = true} ⊆ Ici d := by
    intro w hw
    exact le_of_not_gt (fun h => (threshold_pos ha hx (show f (w,x,i) = true from hw)).ne'
      (hb w i h hi))
  have hh := measureReal_mono (μ := volume) hs
  rw [measureReal_def volume (Ici d),unitInterval.volume_Ici,
    ENNReal.toReal_ofReal (sub_nonneg.mpr d.2.2)] at hh
  change _ ≤ 1 - (1-τ) at hh
  rw [sub_sub_cancel] at hh
  exact hh

private theorem hit_line {P : I → Prop} (hp : ∀ᵐ z : I, P z) {w : I} (hw : w < 1) :
    ∃ z : I, w < z ∧ P z := by
  have hm : volume (Ioi w) ≠ 0 := by
    rw [unitInterval.volume_Ioi]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hw)).ne'
  exact Measure.exists_mem_of_measure_ne_zero_of_ae hm (ae_restrict_of_ae hp)

private theorem active_left (ha : Alternating f) (ht : 0 < τ) (hu : τ < 1)
    (hb : ∀ a b : I, (a:ℝ) < 1-τ → b < lowerCut f → threshold f (a,b) = 0)
    {i y : I} (hi : i < lowerCut f) (hy : upperTrace f i < y)
    (hr : ∀ᵐ z : I, incident f (z,i,y) ≠ τ ∧ (f (z,i,y) = true ↔ incident f (z,i,y) < τ))
    {x : I} (hx : 0 < x) : f (x,i,y) = true := by
  have hm : volume (Ioi (0:I) ∩ Iic x) ≠ 0 := by
    rw [Ioi_inter_Iic,unitInterval.volume_Ioc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hx)).ne'
  obtain ⟨z,⟨hz,hz'⟩,hne,hz''⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hm (ae_restrict_of_ae hr)
  apply Bool.le_iff_imp.mp (ha hz' le_rfl le_rfl)
  apply hz''.mpr
  apply lt_of_le_of_ne _ hne
  unfold incident
  rw [after_zero_above ha hy,add_zero]
  exact prior_le_of_border ha ht hu hb hi hz y

theorem outer_inactive (ha : Alternating f)
    {i y : I} (hy : y < upperTrace f i)
    (hr : ∀ᵐ z : I, f (i,y,z) = true ↔ incident f (i,y,z) < τ)
    {x : I} (hx : (x:ℝ) < 1-τ) : f (x,i,y) ≠ true := by
  intro h
  obtain ⟨w, hw⟩ := lt_iSup_iff.mp hy
  obtain ⟨hw',hw''⟩ := lt_iSup_iff.mp hw
  obtain ⟨z,hz,hz'⟩ := hit_line hr hw'
  have he := hz'.mp (Bool.le_iff_imp.mp (ha le_rfl le_rfl hz.le) (bit_of_lt ha hw''))
  have hs : Ioi x ⊆ {v | prior f (i,y,z) v = true} :=
    fun _ hv => Bool.le_iff_imp.mp (ha (le_of_lt hv) le_rfl le_rfl) h
  have hh := measureReal_mono (μ := volume) hs
  rw [measureReal_def volume (Ioi x),unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr x.2.2)] at hh
  have hh' : 1 - (x:ℝ) ≤ (mass (prior f (i,y,z)) : ℝ) := hh
  unfold incident at he
  linarith [(mass (after f (i,y,z))).2.1]

theorem ae_triple_lines {P : T → Prop} (hp : ∀ᵐ p : T, P p) :
    ∀ᵐ i : I, ∀ᵐ y : I, (∀ᵐ z : I, P (i,y,z)) ∧ (∀ᵐ z : I, P (z,i,y)) := by
  have mp : MeasurePreserving (fun p : T => (p.2.2,p.1,p.2.1)) volume volume :=
    Measure.measurePreserving_swap.comp
      (MeasurePreserving.symm MeasurableEquiv.prodAssoc volume_preserving_prodAssoc)
  have hc := mp.quasiMeasurePreserving.tendsto_ae.eventually hp
  have h : ∀ᵐ p : T, P p ∧ P (p.2.2,p.1,p.2.1) := hp.and hc
  rw [Measure.volume_eq_prod] at h
  filter_upwards [Measure.ae_ae_of_ae_prod h] with i hi
  rw [Measure.volume_eq_prod] at hi
  filter_upwards [Measure.ae_ae_of_ae_prod hi] with y hy
  exact ⟨hy.mono fun _ hz => hz.1,hy.mono fun _ hz => hz.2⟩

theorem low_spectator (ha : Alternating f) (ht : 0 < τ) (hu : τ < 1)
    (hb : ∀ a b : I, (a:ℝ) < 1-τ → b < lowerCut f → threshold f (a,b) = 0)
    (hr : ∀ᵐ p : T, incident f p ≠ τ ∧ (f p = true ↔ incident f p < τ)) :
    ∀ᵐ i : I, ∀ᵐ y : I, i < lowerCut f →
      ((i,y) ∈ leftLow f ↔ upperTrace f i < y) ∧
      (∀ x : I, 0 < x → (x:ℝ) < 1-τ → (f (x,i,y) = true ↔ (i,y) ∈ leftLow f)) := by
  filter_upwards [ae_triple_lines hr,Measure.ae_ne volume (0:I)] with i hi hi'
  have pi : 0 < i := lt_of_le_of_ne (show (0:I) ≤ i from i.2.1) hi'.symm
  filter_upwards [hi,Measure.ae_ne volume (upperTrace f i)] with y hy hy'
  intro h
  rcases lt_or_gt_of_ne hy' with hlt | hgt
  · have hh := hy.1.mono fun _ hz => hz.2
    have hl : (i,y) ∉ leftLow f := by
      intro he
      let d : I := ⟨1-τ,by linarith,by linarith⟩
      obtain ⟨x,hx,hx'⟩ := exists_between (show (0:I) < d from sub_pos.mpr hu)
      exact outer_inactive ha hlt hh hx' (he.2 x hx)
    exact ⟨iff_of_false hl hlt.not_gt,fun _ _ hx => iff_of_false (outer_inactive ha hlt hh hx) hl⟩
  · have hl : (i,y) ∈ leftLow f := ⟨pi,fun _ hx => active_left ha ht hu hb h hgt hy.2 hx⟩
    exact ⟨iff_of_true hl hgt,fun _ hx _ => iff_of_true (hl.2 _ hx) hl⟩

theorem bottom_inversion (ha : Alternating f) (ht : 0 < τ) (hu : τ < 1)
    (hb : ∀ a b : I, (a:ℝ) < 1-τ → b < lowerCut f → threshold f (a,b) = 0)
    (hr : ∀ᵐ p : T, incident f p ≠ τ ∧ (f p = true ↔ incident f p < τ)) :
    ∀ᵐ i : I, i < lowerCut f → 1 - (upperTrace f i:ℝ) = ∫ y, L f i y := by
  filter_upwards [low_spectator ha ht hu hb hr] with i hi
  intro h
  have hv : volume.real (Ioi (upperTrace f i)) = 1 - (upperTrace f i:ℝ) := by
    rw [measureReal_def,unitInterval.volume_Ioi,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (upperTrace f i).2.2)]
  rw [← hv,← integral_indicator_one measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [hi] with y hy
  by_cases hh : upperTrace f i < y
  · rw [indicator_of_mem (show y ∈ Ioi (upperTrace f i) from hh),L,ind,
      indicator_of_mem ((hy h).1.mpr hh)]
    rfl
  · rw [indicator_of_notMem (show y ∉ Ioi (upperTrace f i) from hh),L,ind,
      indicator_of_notMem (mt (hy h).1.mp hh)]

#print axioms bottom_inversion
end Colouring.Continuum
