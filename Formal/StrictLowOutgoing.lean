module

public import StrictLowIncoming

@[expose] public section


/-! The terminal floor pins the outgoing charge on all active
columns in the low strip. Exterior products vanish by the response. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Hessian
open ZPlateau
variable {f : Rule} {s m : I}

lemma W_false {x y z : I} (hh : f (x,y,z) ≠ true) : W f x y z = 0 :=
  indicator_of_notMem (show (x,y,z) ∉ event f from hh) _

lemma W_true {x y z : I} (hh : f (x,y,z) = true) : W f x y z = 1 :=
  indicator_of_mem (show (x,y,z) ∈ event f from hh) _

lemma exterior_zero (h : Selected f) :
    ∀ᵐ x, x < lowerCut (flipOuter f) → (upperTrace (flipOuter f) x:ℝ) ≤ 1 - q f →
      ∀ y, y < lowerCut f → outer f x y = 0 := by
  have he := h.response
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he,
    spectator (flipOuter_meas h.meas) (flipOuter_alt h.alt) (flipOuter_minimal h.meas h.min)]
    with x hx hv
  intro l hl y hy
  unfold outer
  apply integral_eq_zero_of_ae
  filter_upwards [hx,measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (0:I))]
    with p hp hn
  by_cases hu : f (x,p.1,p.2) = true
  · rw [W_true hu,one_mul]
    apply W_false
    intro ht
    have hh : N f x p.1 + D f p.1 p.2 < 1 := hp.mp hu
    have hD : 1 - (y:ℝ) ≤ D f p.1 p.2 := outDeg_lower h.alt (hy.trans_le (lowerCut f).2.2) ht
    have hN : 1 - (upperTrace (flipOuter f) x:ℝ) ≤ N f x p.1 :=
      (hv l p.1 (lt_of_le_of_ne p.1.2.1 hn.symm)).2
    linarith only [hh,hD,hN,hl,show (y:ℝ)<q f from hy]
  simp only [W_false hu,zero_mul,Pi.zero_apply]

lemma active_bound (h : Terminal f m) :
    ∀ᵐ z, upperCut f < (upperTrace f z:ℝ) →
      ∀ y, y < σ m → D f y z ≤ 1 - (upperTrace f z:ℝ) := by
  have he := h.next_zero
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he] with z hz
  intro hl y hy
  have sub : {w | f (y,z,w) = true} ⊆ Ici (upperTrace f z) := by
    intro w hw
    change upperTrace f z ≤ w
    by_contra! h'
    obtain ⟨i,hi,hi',he⟩ := regular_between (le_max_of_le_left w.2.1)
      (max_lt (show (w:ℝ) < upperTrace f z from h') hl) (upperTrace f z).2.2 hz
    have hv : f (y,z,i) = true := Bool.le_iff_imp.mp
      (h.sel.alt le_rfl le_rfl (show w ≤ i from (max_lt_iff.mp hi).1.le)) hw
    have hh : y < 1 := show (y:ℝ)<1 from (show (y:ℝ)<1-(m:ℝ) from hy).trans_le
      (sub_le_self _ m.2.1)
    have hn : (m:ℝ) < inDeg f (z,i) := (lt_sub_comm.mp (show (y:ℝ)<1-(m:ℝ) from hy)).trans_le
      (inDeg_lower h.sel.alt hh hv)
    exact hi'.not_ge (le_of_outDeg_zero h.sel.alt (he (max_lt_iff.mp hi).2 hn))
  have hi := measureReal_mono (μ:=volume) sub
  rwa [measureReal_def volume (Ici _),unitInterval.volume_Ici,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (upperTrace f z).2.2)] at hi

namespace Low
variable (h : Low f s m)
include h

lemma other_zero : ∀ᵐ p : P, p.1 < s → p.2 < s → Z f p.1 p.2 = 0 ∧ outer f p.1 p.2 = 0 := by
  filter_upwards [h.zero_col,measurePreserving_fst.quasiMeasurePreserving.ae
    ((exterior_zero h.term.sel).and h.dualCap)] with p hz he
  intro hl hr
  refine ⟨?_,he.1 (hl.trans_le h.le_cut) (he.2 (hl.trans_le h.le_cut)) _ (hr.trans h.tsmall)⟩
  unfold Z
  apply integral_eq_zero_of_ae
  filter_upwards [volume.ae_ne (0:I)] with z hn
  have hh : f (p.1,z,p.2) ≠ true := fun hh =>
    (threshold_pos h.term.sel.alt (lt_of_le_of_ne z.2.1 hn.symm) hh).ne' (hz (hl.trans_le h.le_cut) hr)
  simp only [W_false hh,zero_mul,Pi.zero_apply]

lemma outgoing : ∀ᵐ y, y < s → 0 < y → ∀ᵐ z, z < lowerCut f →
    1 - (upperTrace f z:ℝ) ≤ D f y z ∧
    (upperCut f < (upperTrace f z:ℝ) → D f y z = 1-(upperTrace f z:ℝ)) := by
  filter_upwards with y l hy
  filter_upwards [active_bound h.term,spectator h.term.sel.meas h.term.sel.alt h.term.sel.min]
    with z he hz
  intro hl
  have hh := (hz hl y hy).2
  exact ⟨hh,fun hu => le_antisymm (he hu y (l.trans_le h.short)) hh⟩

#print axioms outgoing
#print axioms other_zero
end Low
end Colouring.Continuum.Hessian
