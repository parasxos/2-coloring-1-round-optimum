module

public import TreeFlatHeight
public import TreeFlatIntegral
public import LargeBoundary

@[expose] public section


/-! A14. Exclude every positive full-row measure up to the shorter cutoff. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip

variable {f g : Rule} {e X s m l : I} (a : Endpoint f g e X s m)
  (b : FlatLow f (lowerCut (flipOuter f))) (hl : edge g < σ l)

private lemma long_reduce {U d h p b S : ℝ} (hu : 0 < U) (hh : 0 ≤ h)
    (hp' : p ≤ U+h) (hb : 0 ≤ b) (hb' : b ≤ U+h)
    (he : S ≤ -U*(U+h-p)*b+firstPrice d h (U+h-b) (U+h-p)*b+
      p*max (b-h) 0*(U+h-p)) (hs : 0 < S) :
    p < U ∧ S ≤ b*((U-p)*(d-b)-p*h)+(U-p+h)*p*max (b-h) 0 := by
  unfold firstPrice at he
  have hp₁ : p < U := by
    by_contra! hne
    rw [max_eq_right (by linarith : U+h-p-h ≤ 0)] at he
    have hu' : p*max (b-h) 0 ≤ U*b := by
      rcases le_total b h with h'|h'
      · rw [max_eq_right (by linarith : b-h ≤ 0),mul_zero]; exact mul_nonneg hu.le hb
      rw [max_eq_left (by linarith : 0 ≤ b-h)]
      linarith only [mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr h'),
        mul_nonneg hh (sub_nonneg.mpr hb')]
    linarith only [hs,he,mul_le_mul_of_nonneg_right hu' (sub_nonneg.mpr hp')]
  rw [max_eq_left (by linarith : 0 ≤ U+h-p-h)] at he
  exact ⟨hp₁, by linarith only [he]⟩

include a b
omit hl in
theorem rows_zero {h : Rule} {p : Blocks} (c : Prefix f g h l p)
    (hd : gap g ≤ 0.08)
    (hw : (l:ℝ) < t g-max (gap g) (u g/8+2*gap g/5)) :
    rows g l = 0 := by
  have hd' : 0 ≤ gap g := sub_nonneg.mpr a.term.sel.orient
  have hu : 3*gap g ≤ u g := by
    have hh := (a.active.proj.budgets a.active.sel).high
    rw [a.u_eq]
    unfold u
    linarith only [hh,hd]
  have hw' : max (gap g) (u g/8+2*gap g/5) < t g-l := by linarith only [hw]
  obtain ⟨hl₁,hl₂⟩ := max_lt_iff.mp hw'
  have ht := sub_pos.mp (hd'.trans_lt hl₁)
  have hl : edge g < σ l := unitInterval.symm_lt_symm.mpr ht
  have he : height g l = t g-l := by
    change 1-(l:ℝ)-(1-t g) = t g-l
    ring
  rw [← he] at hl₁ hl₂
  have hp := upos a.term.sel
  have hh : 0 ≤ height g l := sub_nonneg.mpr hl.le
  have hpos : 0 < trace g l-baseline f g (σ l) := by
    refine lt_of_lt_of_le (mul_pos a.active.bpos ?_)
      (trace_floor a b c (ht.trans_eq a.t_eq))
    rw [a.u_eq,a.q_eq,a.t_eq]
    have hv := (div_lt_iff₀ (upos a.active.sel)).mp (show area f/u f < q f-t f-bCut f by
      linarith only [OneFlat.effective_width a b])
    linarith only [hv]
  have hr : 0 ≤ rows g l := measureReal_nonneg
  have hr' := (rows_cap _ (core_le a hl)).trans_eq (height_id g l)
  have hv := beta_range a hl
  have hc := trace_refined a b hl hl₁.le hpos
  have h₁ : α g l = u g+height g l-rows g l := by rw [α,height_id]
  have h₂ : u g+height g l-β g l = cols g l := by rw [β,height_id,sub_sub_cancel]
  rw [h₁,← h₂] at hc
  obtain ⟨hr₁,he'⟩ := long_reduce hp hh hr' hv.1 hv.2 hc hpos
  obtain ⟨hb,hb',hs⟩ := band_height hd' hu hl₁.le hl₂.le hv.1 hr hr₁ hpos he'
  refine le_antisymm ?_ hr
  by_contra! hrow
  have hv' : u g < cols g l := by linarith only [h₂,hb']
  have hpaid := (paid_rows a b hl hr₁ hv' hrow).1
  have h₃ : u g-rows g l ≤ rows g l := by linarith only [hu,hpaid,hd']
  have h₄ := mul_le_mul h₃ hl₁.le hd' hrow.le
  linarith only [pos_of_mul_pos_right (hpos.trans_le hs) hb.le,h₄,
    mul_pos (sub_pos.mpr hr₁) hb]

#print axioms rows_zero
end Colouring.Continuum.Large
