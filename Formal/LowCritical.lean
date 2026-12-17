module

public import LowTransfer

@[expose] public section


/-! P13. With the full terminal length, flatness up to the
opposite projection identifies the first projection. Vanishing
opposite area also forces flatness up to the terminal length. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.ActiveProjection
open ZPlateau
variable {f : Rule} {e X m : I} (a : ActiveProjection f e X m)
include a

theorem critical (hb : m=highRank (flipOuter f)) (_hbt : bCut f < t f)
    (hflat : ∀ᵐ x, x < bRank f → upperTrace f x = lowerCut f) : upperCut f=q f := by
  refine le_antisymm (le_of_not_gt fun h => ?_) (upper_cut_ge a.sel.meas a.sel.alt a.sel.min)
  have hl := upperCut_lt a.sel.alt a.proj.positive
  have hm := upperCut_lt (flipOuter_alt a.sel.alt) (flip_plateau_pos a.proj.positive)
  have he := plateau_sign a.sel.meas a.sel.alt a.sel.min hl hm
  rw [Measure.volume_eq_prod] at he
  obtain ⟨x,hx,hx',hi⟩ := regular_between (qpos a.sel).le h hl.le
    (Measure.ae_ae_of_ae_prod he)
  obtain ⟨y,hy,hy',hj⟩ := regular_between (upperCut_box (flipOuter f)).1 hm le_rfl hi
  have hv : bCut f ≤ inverseTrace f x := by
    have hh : Iio (bRank f) ≤ᵐ[volume] {z | upperTrace f z ≤ x} := by
      filter_upwards [hflat] with z hz h'
      exact (hz h').trans_le (show lowerCut f ≤ x from hx.le)
    have hv := len_ae hh
    rw [massIio] at hv
    exact hv
  have hw : upperCut (flipOuter f) ≤ inverseTrace (flipOuter f) y := by
    have hh : Iio m ≤ᵐ[volume] {z | upperTrace (flipOuter f) z ≤ y} := by
      filter_upwards [a.lowCap] with z hz h'
      have hl' : (z:ℝ) < upperCut (flipOuter f) := (show z < highRank (flipOuter f) from
        lt_of_lt_of_eq h' hb)
      exact (hz hl').trans (hb.trans_le (show highRank (flipOuter f) ≤ y from hy.le))
    have hw := len_ae hh
    rw [massIio,hb] at hw
    exact hw
  have hn := plateau_before_cut a.sel.alt (x:=x) (hx'.trans_eq a.proj.closed.1)
  apply (hn y hy').ne
  apply hj.mpr
  unfold bCut at hv
  linarith only [hv,hw]

theorem flat_of_B (hb : area (flipOuter f)=0) :
    ∀ᵐ i, i<σ m → upperTrace f i=lowerCut f := by
  obtain ⟨g,b,hq,ht,_,_,hr,hv,_,_⟩ := a.toProjectionEstimates.replace
  have hl : upperCut g = upperCut f := measureReal_congr (hr.mono fun _ e => by simp [e])
  have ht' : t g = t f := by unfold t q; rw [ht]
  have hq' : q g = q f := by unfold q; rw [hq]
  have hu : upperCut g < 1-t g := by rw [hl,ht']; exact a.Xlow.trans_lt a.Xhigh
  have hp := b.active_width hu (c:=u f) (by
    filter_upwards [hv,zero_area_trace (flipOuter_meas a.sel.meas) (flipOuter_alt a.sel.alt)
      (flipOuter_minimal a.sel.meas a.sel.min) hb] with y hy hy' l
    rw [ht] at l
    rw [hy,(hy' l).2,hq']
    change t f ≤ 1-q f-u f
    unfold u; linarith)
  filter_upwards [hp,hr,volume.ae_ne (0:I)] with i hi hi' hn l
  refine le_antisymm (le_of_not_gt fun he => ?_)
    (lowerCut_le_upperTrace f (lt_of_le_of_ne i.2.1 hn.symm))
  rw [hi',hq,hq'] at hi
  have hx : i < lowerCut f :=
    lt_of_lt_of_le l ((show σ m ≤ lowerCut (flipOuter f) from a.low).trans a.sel.orient)
  have hh := hi l he
  unfold u at hh
  linarith only [hh,a.proj.caps.1 i hx]

#print axioms critical
#print axioms flat_of_B
end Colouring.Continuum.ActiveProjection
