module

public import StrictOneFlatInitial
public import TreeFlatBand

@[expose] public section


/-! A14. The effective width bound pays the entire remaining collision
charge. No lower bound on the gap is needed. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip

variable {f g : Rule} {e X s m l y z ξ : I} (a : Endpoint f g e X s m)
  (b : FlatLow f (lowerCut (flipOuter f))) (hl : edge g < σ l)

private lemma extra_price {A d u T p E : ℝ} (ha : A ∈ Icc (0:ℝ) d)
    (ht : T ≤ p) (he : E ≤ u*d) :
    A*(T-u+max (u-p) 0) + min E (d*T) ≤ d*T := by
  rcases le_total T u with h|h
  · have hb : T-u+max (u-p) 0 ≤ 0 := by
      have hh := max_le (by linarith only [ht] : u-p ≤ u-T) (sub_nonneg.mpr h)
      linarith only [hh]
    linarith only [mul_nonpos_of_nonneg_of_nonpos ha.1 hb,min_le_right E (d*T)]
  rw [max_eq_right (sub_nonpos.mpr (h.trans ht))]
  linarith only [he,min_le_left E (d*T),mul_le_mul_of_nonneg_right ha.2 (sub_nonneg.mpr h)]

def endRate (g : Rule) (l : I) := rows g l*max (β g l-height g l) 0/β g l

include a hl
lemma last_weight (hy : y ∈ J g l) :
    (M g l y-height g l)*kLength g l y ≤ endRate g l*M g l y := by
  have ht := T_nn g l y
  have hp := k_rows a.flat.meas a.flat.alt hy.2
  refine (mul_le_mul (le_max_left _ _) hp ht (le_max_right _ _)).trans ?_
  rw [mul_comm]
  simpa only [add_zero,firstPrice,endRate] using first_chord (d:=0) le_rfl
    (show 0 ≤ height g l from sub_nonneg.mpr hl.le) (ht.trans hp)
    (M_pos a.flat.meas (core_le a hl) y) (M_le a hy)

include b
omit hl in
lemma flat_area : area f ≤ u g*gap g := by
  have hw := OneFlat.effective_width a b
  rw [gap,a.q_eq,a.t_eq,a.u_eq]
  have hp := upos a.active.sel
  linarith only [(div_lt_iff₀ hp).mp (show area f/u f < q f-t f by
    linarith only [hw,a.active.bpos])]

lemma local_refined : ∀ᵐ y:I, y ∈ J g l →
    total g l y+bandRate g l*dA g l y ≤
      anchor g l-u g*M g l y-height g l*(gap g-exc g y)+
      first g l*nA g l y+endRate g l*M g l y := by
  filter_upwards [ck_eq a b hl] with y hk hy
  rw [base_total,rr_eq a hl y,cc_eq a b hl hy.2,hk hy,anchor,bandRate,gap_id,height_id]
  have he : 0 ≤ exc g y := measureReal_nonneg
  have hm := M_pos a.flat.meas (hy.1.trans hy.2).le y
  have hd := dA_range a l y
  have hw := extra_price hd (k_rows a.flat.meas a.flat.alt hy.2) (flat_area a b)
  linarith only [Fwd_cost g l y,charge a b hl hy,first_estimate a hl hy,
    mul_nonneg he hm,mul_nonneg he hd.1,hw,last_weight a hl hy]

#print axioms local_refined
end Colouring.Continuum.Large
