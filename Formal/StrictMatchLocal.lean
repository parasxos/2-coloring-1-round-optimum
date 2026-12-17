module

public import StrictMatchFaces

@[expose] public section


/-! K05. Endpoint chords retaining the weighted exterior charges. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y z ξ : I} {p : Blocks}

variable (a:Source g r) (hl:cEdge g r < σ l)

def priceBase (g:Rule) (r l:I) := (1+(r:ℝ)-2*t g)*(Strip.L g l+gap g)
def firstFil (g:Rule) (r l:I) :=
  Large.firstPrice (gap g) (riseH g r l) (cols g l) (Strip.L g l-rows g l)/(Strip.L g l-rows g l)
def remPrice (g:Rule) (r l y:I) :=
  (M g l y-riseH g r l-gap g)*kLength g l y +
    gap g*max (kLength g l y-(coreK g r-gap g)) 0 + min (WeightedLayer.total g) (gap g*kLength g l y)
lemma bill_form (g:Rule) (r l y:I) :
    bill g r l y =
      (1+(r:ℝ)-2*t g)*rr g l y+(1+(r:ℝ)-2*t g-cc g l y)*ri g l y-row (small g) (σ l) (Fwd g l) y+
      (1+(r:ℝ)-2*t g-rr g l y)*ck g l y-col (small g) (σ l) (Bwd g l) y := by
  rw [bill,Large.base_total]
  ring

include a hl
lemma nA_nn (y : I) : 0 ≤ nA g l y :=
  sub_nonneg.mpr (row_cap (flipOuter_meas a.pins.state.meas) ((a.qedge).trans hl).le y)

omit hl in
lemma nA_le (hy : y ∈ J g l) : nA g l y ≤ Strip.L g l-rows g l :=
  sub_le_sub_left (col_floor a.pins.state.meas a.pins.state.alt hy) _
omit hl in
lemma M_le (hy : y ∈ J g l) : M g l y ≤ Strip.L g l-cols g l :=
  sub_le_sub_left (row_floor a.pins.state.meas a.pins.state.alt hy) _

lemma first_estimate (hy : y ∈ J g l) :
    (nA g l y-riseH g r l)*ri g l y ≤ firstFil g r l*nA g l y := by
  have hd : 0 ≤ gap g := sub_nonneg.mpr a.pins.order.le
  have hv : 0 ≤ cols g l := measureReal_nonneg
  have hi : ri g l y ≤ cols g l + gap g := by
    linarith only [ri_bound a hl y,i_rows a.pins.state.meas a.pins.state.alt hy.2]
  have hu := mul_le_mul (le_max_left (nA g l y-riseH g r l) 0) hi (ri_nn g l y)
    (le_max_right _ _)
  rw [mul_comm (max _ _)] at hu
  exact hu.trans (first_chord hd (show 0 ≤ riseH g r l from sub_nonneg.mpr hl.le)
    hv (nA_nn a hl y) (nA_le a hy))

lemma band_bound : ∀ᵐ ξ:I, ξ ∈ Strip.band g →
    bill g r l ξ ≤ priceBase g r l + gap g*nA g l ξ := by
  filter_upwards [prior_pin a hl] with ξ hξ hx
  have hi : ri g l ξ ≤ gap g := by
    have hz : row (lowerCut g) (σ l) (incomingTrace g l) ξ = 0 := hξ hx
    simpa only [hz,add_zero] using ri_bound a hl ξ
  rw [bill_form,rr_band a hl hx,cc_eq a hl (hx.2.trans ((a.qedge).trans hl)),
    ck_band a hl hx,priceBase,mul_zero]
  have hh : 0 ≤ riseH g r l := sub_nonneg.mpr hl.le
  rw [kgap_id r,span_id a]
  linarith only [Fwd_cost g l ξ,Bwd_cost g l ξ,
    mul_le_mul_of_nonneg_right hi (nA_nn a hl ξ),mul_nonneg hh (ri_nn g l ξ)]

lemma local_bound : ∀ᵐ y:I, y ∈ J g l →
    bill g r l y+gap g*dA g l y ≤
      priceBase g r l-coreK g r*M g l y-riseH g r l*(gap g-exc g y)+
      firstFil g r l*nA g l y+remPrice g r l y := by
  filter_upwards [ck_eq a hl] with y hk hy
  rw [bill_form,rr_eq a hl y,cc_eq a hl hy.2,hk hy,priceBase,remPrice,kgap_id r,span_id a]
  have he : 0 ≤ exc g y := measureReal_nonneg
  have hm := M_pos a.pins.state.meas (hy.1.trans hy.2).le y
  have hd := dA_range a l y
  have hd' := mul_le_mul (le_max_left (kLength g l y-(coreK g r-gap g)) 0) hd.2 hd.1
    (le_max_right _ _)
  linarith only [Fwd_cost g l y,charge a hl hy,first_estimate a hl hy,
    mul_nonneg he hm,mul_nonneg he hd.1,hd']

#print axioms band_bound
#print axioms local_bound


end Colouring.Continuum.Residual.Arms.Step

