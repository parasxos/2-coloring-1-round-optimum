module

public import TreeLargeInputs

@[expose] public section


/-! A13. Direct cubic tangent bounds for the low area. -/

noncomputable section
namespace Colouring.Continuum.Large.Scalar

variable {N D t E e L h : ℝ}

def slope (r : ℝ) := (r-1)/2-3*0.035366*r^2

lemma tangent {r : ℝ} (hl : 2.38 ≤ N) (hr : 3.2 ≤ r) :
    G N ≤ G r + (N-r)*slope r := by
  have hc : 0 ≤ 0.035366*(N+2*r)-1/4 := by linarith only [hl,hr]
  unfold G slope
  linarith only [mul_nonneg (sq_nonneg (N-r)) hc]

lemma G_le {r : ℝ} (hr : 3.64 ≤ r) (hn : r ≤ N) : G N ≤ G r := by
  have hs : slope r ≤ 0 := by
    unfold slope
    linarith only [hr,sq_nonneg (r-3.64)]
  linarith only [tangent (N:=N) (r:=r) (by linarith only [hr,hn])
    (by linarith only [hr]),mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hn) hs]

namespace Inputs
variable (a : Inputs N D t E e)
include a

lemma area_of_tangent {r x : ℝ} (hr : 3.2 ≤ r)
    (hu : 3*(G r + (N-r)*slope r) ≤ N*x) : E < x :=
  lt_of_mul_lt_mul_left (a.ne.trans_le ((mul_le_mul_of_nonneg_left (tangent a.lo.le hr)
    (by norm_num : (0:ℝ)≤3)).trans hu)) (by linarith only [a.lo])

lemma area_cap : E < 0.051 := by
  apply a.area_of_tangent (r:=3.2) le_rfl
  unfold G slope
  linarith only [a.lo]

lemma area_cap₁ (hn : 3.55 ≤ N) : E < 0.040 := by
  apply a.area_of_tangent (r:=3.55) (by norm_num)
  unfold G slope
  linarith only [hn]

lemma area_cap₂ (hn : 3.61 ≤ N) : E < 0.034 := by
  apply a.area_of_tangent (r:=3.61) (by norm_num)
  unfold G slope
  linarith only [hn]

lemma area_cap₃ (hn : 3.64 ≤ N) : E < 0.031 := by
  apply a.area_of_tangent (r:=3.64) (by norm_num)
  unfold G slope
  linarith only [hn]

end Inputs

theorem guard_area (a : Inputs N D t E e) : E < D*(1-D) ∧ E < (1-D)^2 := by
  constructor
  · linarith only [a.area_cap,a.dlow,a.ratio,
      mul_pos (sub_pos.mpr a.dlow) (sub_pos.mpr a.ratio)]
  rcases le_total D 0.77 with h|h
  · linarith only [a.area_cap,h,sq_nonneg (D-0.77)]
  rcases le_total D 0.80 with h'|h'
  · have hh := a.area_cap₁ (by linarith only [a.dhigh,h])
    linarith only [hh,h',sq_nonneg (D-0.8)]
  have hh := a.area_cap₂ (by linarith only [a.dhigh,h'])
  linarith only [hh,a.ratio,sq_nonneg (D-0.813)]

#print axioms guard_area
end Colouring.Continuum.Large.Scalar
