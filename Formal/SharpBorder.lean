module

public import StrictContact
public import CompactCut
public import Low

@[expose] public section


/-!
C02. A full-column transition and the one-sided upper cut coincide.
Use open rectangles to transfer the almost-everywhere response.
Neither a diagonal section nor an endpoint value is privileged.
-/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

def upperTrace (f : Rule) (x : I) := ⨆ z : I, ⨆ _ : z < 1, threshold f (x,z)
def lowerCut (f : Rule) := ⨅ x : I, ⨅ _ : 0 < x, upperTrace f x

private theorem hit_rect {P : T → Prop} (hp : ∀ᵐ p : T, P p)
    {a b c d e g : I} (h : a < b) (h' : c < d) (h'' : e < g) :
    ∃ x y z : I, a < x ∧ x < b ∧ c < y ∧ y < d ∧ e < z ∧ z < g ∧ P (x,y,z) := by
  obtain ⟨b',hb,hb'⟩ := exists_between h
  obtain ⟨d',hd,hd'⟩ := exists_between h'
  obtain ⟨g',hg,hg'⟩ := exists_between h''
  let S := Ioc a b' ×ˢ Ioc c d' ×ˢ Ioc e g'
  have hs : 0 < volume.real S := by
    unfold S
    rw [Tree.vprod,Tree.vprod,Tree.len hb.le,Tree.len hd.le,Tree.len hg.le]
    exact mul_pos (sub_pos.mpr hb) (mul_pos (sub_pos.mpr hd) (sub_pos.mpr hg))
  by_contra! hbad
  have hn : volume S = 0 := by
    have hh := ae_iff.mp hp
    apply measure_mono_null _ hh
    rintro ⟨x,y,z⟩ ⟨hx,hy,hz⟩
    exact hbad x y z hx.1 (hx.2.trans_lt hb') hy.1 (hy.2.trans_lt hd') hz.1 (hz.2.trans_lt hg')
  simp [measureReal_def,hn] at hs

private theorem true_mass {f : Rule} (ha : Alternating f) {x y z : I} (h : f (x,y,z) = true) :
    y ≤ threshold f (x,z) := by
  have hs : Iic y ⊆ {i : I | f (x,i,z) = true} :=
    fun _ hi => Bool.le_iff_imp.mp (ha le_rfl hi le_rfl) h
  have he := measureReal_mono (μ := volume) hs
  rw [measureReal_def volume (Iic y),unitInterval.volume_Iic,ENNReal.toReal_ofReal y.2.1] at he
  exact he

variable {f : Rule} {τ : ℝ}

private theorem cap_below {x y : I} (ha : Alternating f)
    (hr : ∀ᵐ p : T, f p = true ↔ incident f p < τ)
    (hx : (x:ℝ) < 1-τ)
    {i : I} (hi : i < threshold f (x,y)) : upperTrace f i ≤ y := by
  apply iSup_le
  intro z
  apply iSup_le
  intro hz
  by_contra! he
  obtain ⟨a,b,c,ha',ha'',hb,hb',hc,_,hresp⟩ := hit_rect hr hi he hz
  have h1 := bit_of_lt ha (hb'.trans_le (threshold_mono ha (show (i,z) ≤ (a,c) from
    ⟨ha'.le,hc.le⟩)))
  have h2 := hresp.mp h1
  have hs : Ioi x ⊆ {w | prior f (a,b,c) w = true} := by
    intro w hw
    exact Bool.le_iff_imp.mp (ha (le_of_lt hw) le_rfl hb.le) (bit_of_lt ha ha'')
  have he' := measureReal_mono (μ := volume) hs
  rw [measureReal_def volume (Ioi x),unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr x.2.2)] at he'
  have hh : 1-(x:ℝ) ≤ (mass (prior f (a,b,c)) : ℝ) := he'
  unfold incident at h2
  linarith [(mass (after f (a,b,c))).2.1]

private theorem cap_above {x y z : I} (ha : Alternating f)
    (hr : ∀ᵐ p : T, f p = true ↔ incident f p < τ)
    (hx : 1-τ < (x:ℝ)) {c : I} (hc : 0 < c) (he : threshold f (x,c) = 0)
    (hz : 0 < z) (hy : threshold f (z,y) = 0) {i : I} (hi : 0 < i) :
    y ≤ upperTrace f i := by
  by_contra! h
  obtain ⟨a,b,k,ha',ha'',hb,hb',hk,hk',hresp⟩ := hit_rect hr hz (lt_min hc hi) h
  have h1 : f (a,b,k) ≠ true := by
    intro hh
    exact hb.not_ge ((true_mass ha hh).trans
      ((threshold_mono ha (show (a,k) ≤ (z,y) from ⟨ha''.le,hk'.le⟩)).trans_eq hy))
  have h2 := le_of_not_gt (mt hresp.mpr h1)
  have hs : {w | prior f (a,b,k) w = true} ⊆ Ioi x := by
    intro w hw
    by_contra! h'
    have hw' : w ≤ x := le_of_not_gt h'
    exact ha'.not_ge ((true_mass ha (show f (w,a,b) = true from hw)).trans
      ((threshold_mono ha (show (w,b) ≤ (x,c) from
        ⟨hw',hb'.le.trans (min_le_left _ _)⟩)).trans_eq he))
  have he' := measureReal_mono (μ := volume) hs
  rw [measureReal_def volume (Ioi x),unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr x.2.2)] at he'
  have hh : (mass (prior f (a,b,k)) : ℝ) ≤ 1-(x:ℝ) := he'
  have hs' : {w | after f (a,b,k) w = true} ⊆ ({1} : Set I) := by
    intro w hw
    by_contra! h'
    have hw' : w < 1 := lt_of_le_of_ne (show w ≤ (1:I) from w.2.2) h'
    have h3 := true_mass ha (show f (b,k,w) = true from hw)
    have h4 : threshold f (i,w) ≤ upperTrace f i := le_iSup_of_le w (le_iSup_of_le hw' le_rfl)
    exact hk.not_ge (h3.trans ((threshold_mono ha
      (show (b,w) ≤ (i,w) from ⟨hb'.le.trans (min_le_right _ _),le_rfl⟩)).trans h4))
  have hz' : (mass (after f (a,b,k)) : ℝ) ≤ 0 := by
    have hh' := measureReal_mono (μ := volume) hs'
    rw [measureReal_def volume ({1} : Set I),measure_singleton,ENNReal.toReal_zero] at hh'
    exact hh'
  unfold incident at h2
  linarith

theorem border (ha : Alternating f)
    (hr : ∀ᵐ p : T, f p = true ↔ incident f p < τ) (ht : 0 < τ) (hu : τ < 1)
    (hrow : volume.real (fullRows f) < τ) :
    volume.real (fullCols f) = 1 - (lowerCut f:ℝ) ∧
    (∀ x y : I, (x:ℝ) < 1-τ → y < lowerCut f → threshold f (x,y) = 0) ∧
    (∀ y : I, lowerCut f < y → y ∈ fullCols f) := by
  let d : I := ⟨1-τ,by linarith,by linarith⟩
  have above : ∃ x ∈ Ioi d, x ∉ fullRows f := by
    by_contra! h
    have hh := measureReal_mono (μ := volume) (show Ioi d ⊆ fullRows f from fun x => h x)
    rw [measureReal_def volume (Ioi d),unitInterval.volume_Ioi,
      ENNReal.toReal_ofReal (sub_nonneg.mpr d.2.2)] at hh
    change 1-(1-τ) ≤ _ at hh
    linarith
  obtain ⟨x,hx,hx'⟩ := above
  change ¬∀ z : I, 0 < z → 0 < threshold f (x,z) at hx'
  push Not at hx'
  obtain ⟨c,hc,hc'⟩ := hx'
  have hsub : Ioi (lowerCut f) ⊆ fullCols f := by
    intro y hy z hz
    by_contra! h
    apply (not_le_of_gt (show lowerCut f < y from hy))
    exact le_iInf fun i => le_iInf fun hi =>
      cap_above ha hr hx hc (le_antisymm hc' (threshold f (x,c)).2.1) hz
        (le_antisymm h (threshold f (z,y)).2.1) hi
  have cut : ∀ a y : I, (a:ℝ) < 1-τ → 0 < threshold f (a,y) → lowerCut f ≤ y := by
    intro a y h' h
    obtain ⟨i,hi,hi'⟩ := exists_between h
    exact iInf_le_of_le i (iInf_le_of_le hi (cap_below ha hr h' hi'))
  have hsup : fullCols f ⊆ Ici (lowerCut f) := by
    intro y hy
    obtain ⟨a,ha',ha''⟩ := exists_between (show (0:I) < d from sub_pos.mpr hu)
    exact cut a y ha'' (hy a ha')
  refine ⟨le_antisymm ?_ ?_,?_,fun _ hy => hsub hy⟩
  · have hh := measureReal_mono (μ := volume) hsup
    rw [measureReal_def volume (Ici (lowerCut f)),unitInterval.volume_Ici,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (lowerCut f).2.2)] at hh
    exact hh
  · have hh := measureReal_mono (μ := volume) hsub
    rw [measureReal_def volume (Ioi (lowerCut f)),unitInterval.volume_Ioi,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (lowerCut f).2.2)] at hh
    exact hh
  · intro a y ha' hy
    exact le_antisymm (le_of_not_gt fun h => hy.not_ge (cut a y ha' h)) (threshold f (a,y)).2.1

def flipOuter (f : Rule) (p : T) := f (p.2.2,p.2.1,p.1)

theorem flipOuter_meas (hf : Measurable f) : Measurable (flipOuter f) :=
  hf.comp (show Measurable fun p : T => (p.2.2,p.2.1,p.1) by fun_prop)

theorem flipOuter_alt (ha : Alternating f) : Alternating (flipOuter f) :=
  fun _ _ _ _ _ _ h h' h'' => ha h'' h' h

theorem flipOuter_incident (f : Rule) (p : T) :
    incident (flipOuter f) p = incident f (p.2.2,p.2.1,p.1) :=
  add_comm _ _

theorem reverse_outer : MeasurePreserving (fun p : T => (p.2.2,p.2.1,p.1)) volume volume :=
  volume_preserving_prodAssoc.comp ((Measure.measurePreserving_swap.prod
    (MeasurePreserving.id volume)).comp Measure.measurePreserving_swap)

theorem flipOuter_response (hr : ∀ᵐ p : T, f p = true ↔ incident f p < τ) :
    ∀ᵐ p : T, flipOuter f p = true ↔ incident (flipOuter f) p < τ := by
  filter_upwards [reverse_outer.quasiMeasurePreserving.tendsto_ae.eventually hr] with p hp
  rw [flipOuter_incident]
  exact hp

theorem flipOuter_notie (hr : ∀ᵐ p : T, incident f p ≠ τ) :
    ∀ᵐ p : T, incident (flipOuter f) p ≠ τ := by
  filter_upwards [reverse_outer.quasiMeasurePreserving.tendsto_ae.eventually hr] with p hp
  rw [flipOuter_incident]
  exact hp

theorem contact_cuts (ha : Alternating f)
    (hr : ∀ᵐ p : T, f p = true ↔ incident f p < τ) (ht : 0 < τ) (hu : τ < 1)
    (hrow : volume.real (fullRows f) < τ) (hcol : volume.real (fullCols f) < τ)
    (hs : 1 < volume.real (fullRows f) + volume.real (fullCols f)) :
    volume.real (fullCols f) = 1 - (lowerCut f:ℝ) ∧
    volume.real (fullRows f) = 1 - (lowerCut (flipOuter f):ℝ) ∧
    1-τ < (lowerCut f:ℝ) ∧ 1-τ < (lowerCut (flipOuter f):ℝ) ∧
    (lowerCut f:ℝ) + (lowerCut (flipOuter f):ℝ) < 1 ∧
    (∀ x y : I, (x:ℝ) < 1-τ → y < lowerCut f → threshold f (x,y) = 0) ∧
    (∀ x y : I, x < lowerCut (flipOuter f) → (y:ℝ) < 1-τ → threshold f (x,y) = 0) := by
  obtain ⟨hq,hb,_⟩ := border ha hr ht hu hrow
  obtain ⟨hv,hb',_⟩ := border (flipOuter_alt ha) (flipOuter_response hr) ht hu hcol
  change volume.real (fullRows f) = 1 - (lowerCut (flipOuter f):ℝ) at hv
  exact ⟨hq,hv,by linarith,by linarith,by linarith,hb,fun x y hx hy => hb' y x hy hx⟩

#print axioms contact_cuts
end Colouring.Continuum
