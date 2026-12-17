module

public import StrictLowKernel

@[expose] public section


/-! P11. Transfer the one-sided test from the terminal representative
back to the selected rule. No existence of a lower class is assumed. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open ZPlateau
variable {f g : Rule} {e X m s : I}

lemma area_congr_trace (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    (hg : Measurable g) (hb : Alternating g) (h' : Minimal 0 g)
    (hl : lowerCut g = lowerCut f) (hr : ∀ᵐ i, upperTrace g i = upperTrace f i) :
    area g = area f := by
  unfold area
  rw [hl]
  apply setIntegral_congr_ae measurableSet_Iio
  filter_upwards [width_trace hf ha h,width_trace hg hb h',hr] with i hi hi' he
  intro (l : i < lowerCut f)
  rw [hi l,hi' (l.trans_eq hl.symm),he,q,q,hl]

namespace ProjectionEstimates

theorem common_low (a : ProjectionEstimates f e X m) {s : I} (hs : s ≤ σ m)
    (hr : ∀ᵐ i, i < s → upperTrace f i = lowerCut f)
    (hv : ∀ᵐ i, i < s → (upperTrace (flipOuter f) i:ℝ) ≤ 1 - upperCut f) :
    ∀ᵐ i, i < s → upperTrace (flipOuter f) i = lowerCut (flipOuter f) := by
  by_cases hp : 0 < s
  case neg => exact Eventually.of_forall fun i hi => (hp (lt_of_le_of_lt i.2.1 hi)).elim
  obtain ⟨g,hg,hq,ht,_,_,hl,hd,_,_⟩ := a.replace
  have eq : q g = q f := congrArg Subtype.val hq
  have et : t g = t f := congrArg Subtype.val ht
  have eu : u g = u f := by rw [u,u,eq,et]
  have eL : upperCut g = upperCut f := measureReal_congr (hl.mono fun _ h => by simp [h])
  have eM : upperCut (flipOuter g) = upperCut (flipOuter f) :=
    measureReal_congr (hd.mono fun _ h => by simp [h])
  have eb : bCut g = bCut f := by rw [bCut,bCut,eM]
  have ha := area_congr_trace a.sel.meas a.sel.alt a.sel.min hg.sel.meas hg.sel.alt hg.sel.min hq hl
  have hLow : Hessian.Low g s m := by
    refine ⟨hg,hs,hp,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [eq,et]; exact a.proj.less
    · rw [eL,et]; linarith only [a.Xlow,a.Xhigh]
    · rw [eb,eq]; exact a.proj.orient.2
    · filter_upwards [hl] with x hx
      rw [hx,hq,et]
      exact a.proj.caps.1 x
    · filter_upwards [hd] with x hx
      rw [hx,ht,eq]
      exact a.proj.caps.2 x
    · filter_upwards [hl,hr] with x hx hx'
      rw [hx,hq]; exact hx'
    · filter_upwards [hd,hv] with x hx hx'
      rw [hx,eL]; exact hx'
    · filter_upwards [hl] with x hx
      rw [hx,eb,eL]
      exact a.proj.r_before a.sel x
    · filter_upwards [hd] with x hx
      rw [hx,ht,eM]
      intro h'
      exact (upper_le_plateau _).trans (trace_lower_plateau (flipOuter_meas a.sel.meas)
        (flipOuter_alt a.sel.alt) (flipOuter_minimal a.sel.meas a.sel.min) h')
    rw [ha,eq,eb,eu]
    exact a.proj.area_bound
  filter_upwards [hLow.vanish,hd] with i hi hd'
  intro hx
  rw [← hd',← ht]
  exact Subtype.ext (sub_eq_zero.mp (hi hx))

#print axioms common_low
end ProjectionEstimates
end Colouring.Continuum
