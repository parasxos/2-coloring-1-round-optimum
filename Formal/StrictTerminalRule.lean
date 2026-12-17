module

public import StrictTerminalFirst

@[expose] public section


/-! P09. The limiting rule clamps proper thresholds at m and leaves
a complete column complete. The outer positions use the upper traces. -/

open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Terminal
variable {f : Rule} {e X m : I}

def clampAt (m y : I) := if y = 1 then 1 else min y m
def extendAt (f : Rule) (m x y : I) :=
  if m < x then (if m < y then 1 else upperTrace (flipOuter f) y)
  else if m < y then upperTrace f x else threshold f (x,y)

def terminalRule (f : Rule) (m : I) (p : T) : Bool :=
  if p.2.1 < clampAt m (extendAt f m p.1 p.2.2) then true else false

lemma extend_symm (f : Rule) (m x y : I) : extendAt (flipOuter f) m x y = extendAt f m y x := by
  unfold extendAt
  split_ifs <;> rfl

lemma terminal_symm (f : Rule) (m : I) :
    terminalRule (flipOuter f) m = flipOuter (terminalRule f m) := by
  funext p
  unfold terminalRule
  rw [extend_symm]
  rfl

lemma clamp_mono (m : I) : Monotone (clampAt m) := by
  intro x y he
  by_cases hy : y = 1
  · rw [show clampAt m y = 1 by simp [clampAt,hy]]
    exact (clampAt m x).2.2
  have hx : x ≠ 1 := fun e => hy (le_antisymm y.2.2 (e.symm.trans_le he))
  simp only [clampAt,hx,hy,ite_false]
  exact min_le_min_right _ he

lemma extend_mono (ha : Alternating f) (hm : m < 1) (y : I) :
    Monotone (fun x => extendAt f m x y) := by
  intro a b hab
  by_cases h : m < a
  · simp [extendAt,h,h.trans_le hab]
  by_cases hb : m < b
  · by_cases hy : m < y
    · simp [extendAt,h,hb,hy]
      exact (upperTrace f a).2.2
    simp only [extendAt,h,hb,hy,ite_false,ite_true]
    exact threshold_le_upperTrace (flipOuter f) y ((le_of_not_gt h).trans_lt hm)
  by_cases hy : m < y
  · simp only [extendAt,h,hb,hy,ite_false,ite_true]
    exact upperTrace_mono ha hab
  simp only [extendAt,h,hb,hy,ite_false]
  exact threshold_mono ha (show (a,y) ≤ (b,y) from ⟨hab,le_rfl⟩)

lemma terminal_alt (ha : Alternating f) (hm : m < 1) : Alternating (terminalRule f m) := by
  intro a b c x y z ha' hb hc
  have hh : extendAt f m x c ≤ extendAt f m x z := by
    rw [← extend_symm f m c x,← extend_symm f m z x]
    exact extend_mono (flipOuter_alt ha) hm x hc
  have he := clamp_mono m ((extend_mono ha hm c ha').trans hh)
  apply Bool.le_iff_imp.mpr
  simp [terminalRule]
  exact fun h => (hb.trans_lt h).trans_le he

lemma terminal_meas (hf : Measurable f) (ha : Alternating f) (m : I) :
    Measurable (terminalRule f m) := by
  have hm {u : T → I} (hu : Measurable u) : MeasurableSet {x | m < u x} :=
    measurableSet_lt (α:=I) measurable_const hu
  have he : Measurable (fun p : T => extendAt f m p.1 p.2.2) :=
    Measurable.ite (hm measurable_fst)
      (Measurable.ite (hm measurable_snd.snd) measurable_const
        ((upperTrace_mono (flipOuter_alt ha)).measurable.comp measurable_snd.snd))
      (Measurable.ite (hm measurable_snd.snd)
        ((upperTrace_mono ha).measurable.comp measurable_fst)
        ((threshold_meas hf).comp (measurable_fst.prodMk measurable_snd.snd)))
  exact Measurable.ite (measurableSet_lt measurable_snd.fst
    ((clamp_mono m).measurable.comp he)) measurable_const measurable_const

lemma threshold_term (f : Rule) (m x y : I) :
    threshold (terminalRule f m) (x,y) = clampAt m (extendAt f m x y) := by
  apply Subtype.ext
  change volume.real {b | terminalRule f m (x,b,y) = true} = _
  rw [show {b | terminalRule f m (x,b,y) = true} = Iio (clampAt m (extendAt f m x y)) by
    ext; simp [terminalRule],massIio]

lemma trace_term (ha : Alternating f) (hm : m < 1) (hu : upperCut f ≤ (m:ℝ)) (x : I) :
    upperTrace (terminalRule f m) x = clampAt m (upperTrace f x) := by
  obtain ⟨i,hi,hi'⟩ := exists_between hm
  have e : extendAt f m x i = upperTrace f x := by
    by_cases h : m < x
    · simp only [extendAt,h,hi,ite_true]
      exact (upper_after_cut ha (hu.trans_lt h)).symm
    simp [extendAt,h,hi]
  refine le_antisymm ?_ ?_
  · apply iSup_le
    intro z
    apply iSup_le
    intro hz
    rw [threshold_term]
    apply clamp_mono
    by_cases h : m < x
    · rw [upper_after_cut ha (hu.trans_lt h)]
      exact (extendAt f m x z).2.2
    by_cases h' : m < z
    · simp [extendAt,h,h']
    simp only [extendAt,h,h',ite_false]
    exact threshold_le_upperTrace f x hz
  rw [← e,← threshold_term]
  exact threshold_le_upperTrace _ _ hi'

lemma cut_term (ha : Alternating f) (hm : m < 1) (hu : upperCut f ≤ (m:ℝ))
    (hl : lowerCut f ≤ m) : lowerCut (terminalRule f m) = lowerCut f := by
  apply le_antisymm
  · apply le_iInf; intro x; apply le_iInf; intro hx
    refine (lowerCut_le_upperTrace _ hx).trans ?_
    rw [trace_term ha hm hu]
    unfold clampAt
    split
    · exact le_of_eq (show upperTrace f x = 1 by assumption).symm
    exact min_le_left _ _
  apply le_iInf; intro x; apply le_iInf; intro hx
  rw [trace_term ha hm hu]
  unfold clampAt
  split
  · exact (lowerCut f).2.2
  exact le_min (lowerCut_le_upperTrace _ hx) hl

#print axioms terminal_alt
#print axioms trace_term
end Colouring.Continuum.Terminal
