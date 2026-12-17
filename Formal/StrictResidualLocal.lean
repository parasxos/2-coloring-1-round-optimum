module

public import StrictResidualRight

@[expose] public section


/-! R09. The original optimizer satisfies both local estimates, with and without the full-row cap. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (hl : edge g<σ l)


include a b hl
lemma local_price (ha : area f = 0) : ∀ᵐ y:I, y∈J g l →
    Large.total g l y + debit g l y ≤
      anchor g l-height g l*Large.gap g + firstGain g l y + lastGain g l y - u g*M g l y := by
  filter_upwards [ck_eq a b hl] with y hk hy
  rw [base_total,rr_eq a hl y,cc_eq a b hl hy.2,hk hy,no_extra a ha hy.1,anchor,
    lastGain,firstGain,gap_id,height_id]
  have hc := charge a b hl hy
  rw [ha] at hc
  unfold Large.gap
  linarith only [hc,min_le_left (0:ℝ) ((q g-t g)*kLength g l y)]

lemma basic (ha : area f=0) (hd : Large.gap g ≤ u g) (hp : 0<rows g l) :
    ∀ᵐ y:I, y∈J g l →
      Large.total g l y + debit g l y ≤ anchor g l-height g l*Large.gap g +
      u g * max (nA g l y - height g l) 0 +
      (max (raw g l) 0/β g l-u g)*M g l y := by
  filter_upwards [local_price a b hl ha,prior_le a b ha hp] with y hh he hy
  have hx := mul_le_mul (le_max_left (nA g l y-height g l) 0) (he hy)
    (ri_nn g l y) (le_max_right _ _)
  have hc := hh hy
  unfold firstGain at hc
  linarith only [hc,Fwd_cost g l y,hx,last_estimate a hl hd hp hy]

lemma both_faces (ha : area f=0) (hd : Large.gap g ≤ u g) (hp : 0<rows g l)
    (hα : 0<α g l) {X : ℝ} (hx : X = firstPrice g l ∨ X = u g*max (α g l-height g l) 0) :
    ∀ᵐ y:I, y∈J g l →
      Large.total g l y + debit g l y ≤ anchor g l-height g l*Large.gap g +
      X/α g l*nA g l y + (max (raw g l) 0/β g l-u g)*M g l y := by
  filter_upwards [local_price a b hl ha,basic a b hl ha hd hp] with y hh he hy
  rcases hx with rfl|rfl
  · linarith only [hh hy,first_estimate a hl hα hy,last_estimate a hl hd hp hy]
  have hc := chord_pos (show 0≤height g l from sub_nonneg.mpr hl.le)
    (nA_nn a hl y) (nA_le a hy)
  refine (he hy).trans (add_le_add_left (add_le_add_right ?_ _) _)
  rw [div_mul_eq_mul_div,le_div_iff₀ hα]
  linarith only [mul_le_mul_of_nonneg_left hc (upos a.term.sel).le]

#print axioms both_faces


end Colouring.Continuum.Residual
