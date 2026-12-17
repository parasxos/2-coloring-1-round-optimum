module

public import SharpLargeFaces
public import SharpLargeChord

@[expose] public section


/-! A12. Pointwise estimates before integration in joint-large-flat (4).
The charge for band centres is retained until the two faces are joined. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip
open Collapse (Bounded)

variable {f g : Rule} {e X s m l y z ξ : I} (a : Endpoint f g e X s m)
  (b : FlatLow f (lowerCut (flipOuter f))) (hl : edge g < σ l)

def anchor (g : Rule) (l : I) := (1-2*t g)*(Strip.L g l+gap g)
def first (g : Rule) (l : I) :=
  firstPrice (gap g) (height g l) (cols g l) (Strip.L g l-rows g l)/(Strip.L g l-rows g l)
def residue (f g : Rule) (l y : I) :=
  (M g l y-height g l-gap g)*kLength g l y +
    gap g*max (kLength g l y-(u g-gap g)) 0 + min (area f) (gap g*kLength g l y)

lemma base_total (g : Rule) (l y : I) :
    total g l y =
      (1-2*t g)*rr g l y+(1-2*t g-cc g l y)*ri g l y-row (small g) (σ l) (Fwd g l) y+
      (1-2*t g-rr g l y)*ck g l y-col (small g) (σ l) (Bwd g l) y := by
  unfold total left right rr ri cc ck Fwd Bwd
  ring

lemma ri_nn (g : Rule) (l y : I) : 0 ≤ ri g l y :=
  integral_nonneg (fun _ => (ind_box _ _).1)
lemma Fwd_cost (g : Rule) (l y : I) : 0 ≤ row (small g) (σ l) (Fwd g l) y :=
  integral_nonneg (fun _ => Fwd_nn _ _ _)
lemma Bwd_cost (g : Rule) (l y : I) : 0 ≤ col (small g) (σ l) (Bwd g l) y :=
  integral_nonneg (fun _ => Bwd_nn _ _ _)
lemma T_nn (g : Rule) (l y : I) : 0 ≤ kLength g l y :=
  integral_nonneg (fun _ => (ind_box _ _).1)

include a hl
lemma nA_nn (y : I) : 0 ≤ nA g l y :=
  sub_nonneg.mpr (row_cap (flipOuter_meas a.flat.meas) ((left_core a.term.sel).trans hl).le y)

omit hl in
lemma nA_le (hy : y ∈ J g l) : nA g l y ≤ Strip.L g l-rows g l :=
  sub_le_sub_left (col_floor a.flat.meas a.flat.alt hy) _
omit hl in
lemma M_le (hy : y ∈ J g l) : M g l y ≤ Strip.L g l-cols g l :=
  sub_le_sub_left (row_floor a.flat.meas a.flat.alt hy) _

lemma first_estimate (hy : y ∈ J g l) :
    (nA g l y-height g l)*ri g l y ≤ first g l*nA g l y := by
  have hd : 0 ≤ gap g := sub_nonneg.mpr a.term.sel.orient
  have hv : 0 ≤ cols g l := measureReal_nonneg
  have hi : ri g l y ≤ cols g l + gap g := by
    linarith only [ri_bound a hl y,i_rows a.flat.meas a.flat.alt hy.2]
  have hu := mul_le_mul (le_max_left (nA g l y-height g l) 0) hi (ri_nn g l y)
    (le_max_right _ _)
  rw [mul_comm (max _ _)] at hu
  exact hu.trans (first_chord hd (show 0 ≤ height g l from sub_nonneg.mpr hl.le)
    hv (nA_nn a hl y) (nA_le a hy))

include b
lemma band_bound : ∀ᵐ ξ:I, ξ ∈ Strip.band g →
    total g l ξ ≤ anchor g l + gap g*nA g l ξ := by
  filter_upwards [prior_pin a hl] with ξ hξ hx
  have hi : ri g l ξ ≤ gap g := by
    have hz : row (lowerCut g) (σ l) (incomingTrace g l) ξ = 0 := hξ hx
    simpa only [hz,add_zero] using ri_bound a hl ξ
  rw [base_total,rr_band a b hl hx,cc_eq a b hl (hx.2.trans ((left_core a.term.sel).trans hl)),
    ck_band a b hl hx,anchor,mul_zero]
  have hh : 0 ≤ height g l := sub_nonneg.mpr hl.le
  rw [gap_id,height_id]
  linarith only [Fwd_cost g l ξ,Bwd_cost g l ξ,
    mul_le_mul_of_nonneg_right hi (nA_nn a hl ξ),mul_nonneg hh (ri_nn g l ξ)]

lemma local_bound : ∀ᵐ y:I, y ∈ J g l →
    total g l y+gap g*dA g l y ≤
      anchor g l-u g*M g l y-height g l*(gap g-exc g y)+
      first g l*nA g l y+residue f g l y := by
  filter_upwards [ck_eq a b hl] with y hk hy
  rw [base_total,rr_eq a hl y,cc_eq a b hl hy.2,hk hy,anchor,residue,gap_id,height_id]
  have he : 0 ≤ exc g y := measureReal_nonneg
  have hm := M_pos a.flat.meas (hy.1.trans hy.2).le y
  have hd := dA_range a l y
  have hd' := mul_le_mul (le_max_left (kLength g l y-(u g-gap g)) 0) hd.2 hd.1
    (le_max_right _ _)
  linarith only [Fwd_cost g l y,charge a b hl hy,first_estimate a hl hy,
    mul_nonneg he hm,mul_nonneg he hd.1,hd']

#print axioms band_bound
#print axioms local_bound
end Colouring.Continuum.Large
