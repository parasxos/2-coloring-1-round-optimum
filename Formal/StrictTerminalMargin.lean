module

public import StrictTerminalSelected
public import SharpProjectionSign
public import SharpProjectionInverse

@[expose] public section


/-! P09. Strict coefficient bounds for every potential loss of trace.
The left-hand bound uses the sign test at the new rule, whose opposite
inverse takes its maximal value throughout the terminal interval. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Terminal
open ZPlateau
variable {f : Rule} {e X m : I}

lemma left_strict (h : ProjectionEstimates f e X m) :
    ∀ᵐ x : I, (x:ℝ) < upperCut f → A f x < bCut f := by
  let g := terminalRule f m
  have hh : Selected g := terminal_sel h
  have l : upperCut g = upperCut f := upper_eq h.sel.alt h.high (left_cut h)
  have r : upperCut (flipOuter g) = upperCut (flipOuter f) := by
    unfold g
    rw [← terminal_symm]
    exact upper_eq (flipOuter_alt h.sel.alt) h.high h.above
  have hp := plateau_sign hh.meas hh.alt hh.min (l.trans_lt ((left_cut h).trans_lt h.high))
    (r.trans_lt (h.above.trans_lt h.high))
  rw [Measure.volume_eq_prod] at hp
  filter_upwards [Measure.ae_ae_of_ae_prod hp] with x hx
  intro hi
  obtain ⟨y,hy,hy',he⟩ := regular_between m.2.1 (show (m:ℝ)<1 from h.high) le_rfl hx
  have hn : threshold g (x,y) ≠ 1 :=
    ((threshold_le_upperTrace g x (show y < 1 from hy')).trans_lt
      (upper_before_cut hh.alt (x:=x) (hi.trans_eq l.symm))).ne
  have hl : A g x = A f x := inv_early h.sel.alt h.high (left_cut h) (hi.trans_le (left_cut h))
  have hr : A (flipOuter g) y = upperCut (flipOuter f) := by
    unfold g
    rw [← terminal_symm]
    exact inv_late (flipOuter_alt h.sel.alt) h.high h.above hy hy'
  have hu : A g x + A (flipOuter g) y < 1 := lt_of_not_ge (fun e => hn (he.mpr e))
  rw [hl,hr] at hu
  exact lt_sub_iff_add_lt.mpr hu

lemma right_bounded (h : ProjectionEstimates f e X m) :
    ∀ᵐ y : I, (y:ℝ) < upperCut (flipOuter f) → A (flipOuter f) y ≤ t f := by
  have ha := flipOuter_alt h.sel.alt
  have he := plateau_inverse (flipOuter_meas h.sel.meas) ha (flipOuter_minimal h.sel.meas h.sel.min)
  filter_upwards [he] with y hy
  intro hh
  exact (hy (plateau_before_cut ha (hh.trans_eq h.proj.closed.2))).trans_le
    (lower_le_cut (hh.trans_le (upperCut_box _).2))

lemma left_margin (h : ProjectionEstimates f e X m) :
    ∀ᵐ x : I, (x:ℝ) < upperCut f → m < upperTrace f x → A f x < b f x := by
  filter_upwards [left_strict h] with x hx
  intro hu hr
  have l : q f ≤ (x:ℝ) := le_of_not_gt fun he =>
    (show (m:ℝ) < upperTrace f x from hr).not_ge
      ((h.proj.caps.1 x he).trans (by linarith only [h.low]))
  have hl : e < x := show (e:ℝ) < x by linarith only [l,h.proj.edge,tpos h.sel]
  have lt : lowerCut (flipOuter f) < σ x := by
    change t f < 1-(x:ℝ)
    linarith only [hu,h.Xlow,h.Xhigh]
  change A f x < 1-(upperTrace (flipOuter f) (σ x):ℝ)
  rw [h.proj.band _ lt (unitInterval.symm_lt_symm.mpr hl)]
  exact hx hu

lemma right_margin (h : ProjectionEstimates f e X m) :
    ∀ᵐ x : I, (σ x:ℝ) < upperCut (flipOuter f) → m < upperTrace (flipOuter f) (σ x) →
      ZPlateau.B f x < a f x := by
  have he := unitInterval.measurePreserving_symm.quasiMeasurePreserving.ae
    ((right_bounded h).and ((volume.ae_ne (lowerCut (flipOuter f))).and (volume.ae_ne (σ e))))
  filter_upwards [he] with x hx
  intro hu hr
  have l : lowerCut (flipOuter f) ≤ σ x := le_of_not_gt fun hh =>
    (show (m:ℝ) < upperTrace (flipOuter f) (σ x) from hr).not_ge
      ((h.proj.caps.2 _ hh).trans (by linarith only [h.low,h.proj.less]))
  have hl : x < e := by
    apply unitInterval.symm_lt_symm.mp
    apply lt_of_le_of_ne _ hx.2.2.symm
    exact le_of_not_gt (fun z => (show (m:ℝ) < upperTrace (flipOuter f) (σ x) from hr).not_ge
      ((h.proj.band _ (lt_of_le_of_ne l hx.2.1.symm) z).trans_le h.above))
  have hv : (upperTrace f x:ℝ) ≤ X := h.proj.x_upper _ hl
  exact (hx.1 hu).trans_lt (show t f < 1-(upperTrace f x:ℝ) by linarith only [hv,h.Xhigh])

#print axioms left_margin
#print axioms right_margin
end Colouring.Continuum.Terminal
