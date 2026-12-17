module

public import StrictTerminalSecond

@[expose] public section


/-! P09. Selection and exact terminal identities at the limiting rule. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Terminal
open ZPlateau
variable {f : Rule} {e X m : I}

lemma left_cut (h : ProjectionEstimates f e X m) : upperCut f ≤ (m:ℝ) :=
  h.Xlow.trans (le_of_lt h.X_lt)

lemma lc_eq (h : ProjectionEstimates f e X m) :
    lowerCut (terminalRule f m) = lowerCut f :=
  cut_term h.sel.alt h.high (left_cut h)
    ((upper_cut_ge h.sel.meas h.sel.alt h.sel.min).trans (left_cut h))

lemma rc_eq (h : ProjectionEstimates f e X m) :
    lowerCut (flipOuter (terminalRule f m)) = lowerCut (flipOuter f) := by
  rw [← terminal_symm]
  exact cut_term (flipOuter_alt h.sel.alt) h.high h.above (h.sel.orient.trans
    ((upper_cut_ge h.sel.meas h.sel.alt h.sel.min).trans (left_cut h)))

lemma terminal_sel (h : ProjectionEstimates f e X m) : Selected (terminalRule f m) := by
  refine ⟨terminal_meas h.sel.meas h.sel.alt _,terminal_alt h.sel.alt h.high,?_,?_⟩
  · have eq := terminal_min h
    have e₁ : mean (terminalRule f m) = mean f := congrArg Prod.snd eq
    unfold Minimal
    rw [eq,e₁]
    exact h.sel.min
  rw [lc_eq h,rc_eq h]
  exact h.sel.orient

lemma bit_right (ha : Alternating f) (hm : m < 1) (hu : upperCut f ≤ (m:ℝ))
    {x b y : I} (hy : m < y) : terminalRule f m (x,b,y) = true ↔
      b < upperTrace (terminalRule f m) x := by
  have he : extendAt f m x y = upperTrace f x := by
    by_cases h : m < x
    · simp [extendAt,h,hy,upper_after_cut ha (hu.trans_lt h)]
    simp [extendAt,h,hy]
  simp [terminalRule,he,trace_term ha hm hu]

theorem terminal_ok (h : ProjectionEstimates f e X m) : Terminal (terminalRule f m) m := by
  have mp : MeasurePreserving (fun p : T => p.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  refine ⟨terminal_sel h,h.high,?_,?_,?_,?_⟩
  · unfold t q; rw [rc_eq h]; exact h.low
  · filter_upwards with p hp
    rw [← terminal_symm]
    have he := bit_right (flipOuter_alt h.sel.alt) h.high h.above
      (x:=p.2.2) (b:=p.2.1) hp
    rw [terminal_symm] at he ⊢
    exact he
  · exact Eventually.of_forall fun _ hp => bit_right h.sel.alt h.high (left_cut h) hp
  filter_upwards [mp.quasiMeasurePreserving.ae (volume.ae_ne (1:I))] with p hn
  intro hp
  rw [threshold_term]
  have hb : p.2.1 < 1 := lt_of_le_of_ne p.2.1.2.2 hn
  have aux (a : I) : clampAt m a = 1 ↔ a = 1 := by
    by_cases e : a = 1
    · simp [clampAt,e]
    simp only [clampAt,e,ite_false,iff_false]
    exact ((min_le_right a m).trans_lt h.high).ne
  simp [terminalRule,clamped_high hp hb,aux]

lemma upper_eq (ha : Alternating f) (hm : m < 1) (hu : upperCut f ≤ (m:ℝ)) :
    upperCut (terminalRule f m) = upperCut f := by
  unfold upperCut
  congr 1
  ext x
  simp only [mem_setOf_eq,trace_term ha hm hu]
  by_cases e : upperTrace f x = 1
  · simp [clampAt,e]
  exact iff_of_true (by rw [clampAt,ite_eq_right e]; exact (min_le_right _ _).trans_lt hm)
    (lt_of_le_of_ne (upperTrace f x).2.2 e)

lemma inv_early (ha : Alternating f) (hm : m < 1) (hu : upperCut f ≤ (m:ℝ))
    {x : I} (hx : x < m) : A (terminalRule f m) x = A f x := by
  unfold A inverseTrace
  congr 1
  ext y
  simp only [mem_setOf_eq,trace_term ha hm hu]
  exact not_lt.symm.trans ((not_congr (clamped_low hx _)).trans not_lt)

lemma inv_late (ha : Alternating f) (hm : m < 1) (hu : upperCut f ≤ (m:ℝ))
    {x : I} (hx : m < x) (hx' : x < 1) : A (terminalRule f m) x = upperCut f := by
  unfold A inverseTrace upperCut
  congr 1
  ext y
  simp only [mem_setOf_eq,trace_term ha hm hu]
  rw [← not_lt,clamped_high hx hx']
  exact ⟨lt_of_le_of_ne (upperTrace f y).2.2,ne_of_lt⟩

#print axioms terminal_ok
end Colouring.Continuum.Terminal
