module

public import LowTable
public import StrictTerminalFinal
public import TreeActive

@[expose] public section


/-! P12. Retain the original upper traces through the terminal
replacement and use the simultaneous flat interval on that rule. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.ProjectionEstimates
open ZPlateau
variable {f : Rule} {e X m : I}

theorem represent (a : ProjectionEstimates f e X m) {s : I} (hs : 0 < s) (hsm : s ≤ σ m)
    (hflat : ∀ᵐ i, i<s → upperTrace f i=lowerCut f ∧
      upperTrace (flipOuter f) i=lowerCut (flipOuter f)) :
    ∃ g : Rule, Terminal g m ∧ Initial g s ∧ TradeTable g s m ∧
      lowerCut g = lowerCut f ∧ lowerCut (flipOuter g) = lowerCut (flipOuter f) ∧
      (∀ᵐ i, upperTrace g i = upperTrace f i) ∧
      (∀ᵐ i, upperTrace (flipOuter g) i = upperTrace (flipOuter f) i) ∧
      j g+H g = j f+H f := by
  obtain ⟨g,b,hq,ht,hr',hv',hr,hv,hl,hm⟩ := a.replace
  have st : s ≤ lowerCut (flipOuter g) := hsm.trans (show σ m ≤ lowerCut (flipOuter g) from b.low)
  have low : FlatLow g s := by
    refine ⟨b.sel.meas,b.sel.alt,b.sel.min,hs,st.trans b.sel.orient,st,?_,?_,?_,?_,?_⟩
    · have h := upos b.sel
      unfold u t q at h
      linarith only [h]
    · intro x hx
      rw [hq] at hx
      have hh := a.proj.caps.1 x hx
      unfold t q at hh
      rw [ht]
      rcases hr' x with he|he
      · exact le_trans (show (upperTrace g x:ℝ) ≤ upperTrace f x from
          he.trans_le (min_le_left _ _)) hh
      rwa [he]
    · intro x hx
      rw [ht] at hx
      have hh := a.proj.caps.2 x hx
      unfold q at hh
      rw [hq]
      rcases hv' x with he|he
      · exact le_trans (show (upperTrace (flipOuter g) x:ℝ) ≤ upperTrace (flipOuter f) x from
          he.trans_le (min_le_left _ _)) hh
      rwa [he]
    · filter_upwards [hr,hflat] with i hi hi' l
      rw [hi,(hi' l).1,hq]
    · filter_upwards [hv,hflat] with i hi hi' l
      rw [hi,(hi' l).2,ht]
  have hu : upperCut g = upperCut f := measureReal_congr (hr.mono fun _ e => by simp [e])
  have hw : upperCut (flipOuter g) = upperCut (flipOuter f) :=
    measureReal_congr (hv.mono fun _ e => by simp [e])
  refine ⟨g,b,low.initial b.sel.orient,low.table b (hu.trans_le (Terminal.left_cut a))
    (hw.trans_le a.above) ?_ ?_,hq,ht,hr,hv,b.sel.identity.trans a.sel.identity.symm⟩
  · filter_upwards [hr,hl] with x hx he
    rw [hu,hx]; exact he
  · filter_upwards [hv,hm] with x hx he
    rw [hw,hx]; exact he

#print axioms represent
end Colouring.Continuum.ProjectionEstimates
