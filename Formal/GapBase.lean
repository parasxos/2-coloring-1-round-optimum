module

public import GapSquare
public import StrictCutCompare

@[expose] public section


/-! A01 and A05. Compare the midpoint directly with the optimal binary rank. -/
open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Endpoint
open ZPlateau Intermediate
variable {f g : Rule} {e X s m : I} {k : ℝ} (a : Endpoint f g e X s m)
include a

theorem midpoint_le (hk : Sharp.BinaryMinimum gamma k) : (q f+t f)/2 ≤ (1-k)/2 := by
  let d := a.active.proj.budgets a.active.sel
  have hm := d.first_charge.trans (show Sharp.BandData.cut (q f) (t f) (u f) (bCut f) *
      (1-area f/(q f*u f)) ≤ Sharp.BandData.mass (q f) (t f) (u f) by
    refine le_trans ?_ d.cut_le
    exact mul_le_of_le_one_right d.cut_pos.le
      (sub_le_self _ (div_nonneg d.Ap (mul_pos d.qp d.up).le)))
  let v := (1-k)/2
  let w := (q f+t f)/2
  have hl : 0.37230 < v := hk.bounds.1
  have he : Sharp.base v ≤ w^2*(1-2*w) := by
    refine ((attained a.active.sel hk).trans hm).trans_eq ?_
    unfold Sharp.BandData.mass w u
    ring
  change w ≤ v
  by_contra! h
  have hp := mul_pos (sub_pos.mpr h) (show 0 < 2*(w^2+w*v+v^2)-w-v by
    nlinarith only [hl,h,sq_nonneg (w-v),sq_nonneg (w+v-0.744)])
  unfold Sharp.base at he
  linarith only [he,hp]

theorem frame (hk : Sharp.BinaryMinimum gamma k) (hd : q f-t f ≤ 0.003) :
    SmallGap.Frame (q f) (t f) (u f) ((q f+t f)/2) ((1-k)/2) (area (flipOuter f))
      (area f) (bCut f) := by
  have h := a.active
  have d := h.proj.budgets h.sel
  exact ⟨rfl,rfl,h.proj.less,hd,h.sel.cuts.2.2.2.2.1,h.sel.cuts.2.2.2.2.2,
    hk.bounds.1,hk.bounds.2,h.bpos,h.bcap,d.Ap,d.Bp,h.leftArea,
    (attained h.sel hk).trans h.proj.total_bound⟩

#print axioms midpoint_le
#print axioms frame
end Colouring.Continuum.Endpoint
