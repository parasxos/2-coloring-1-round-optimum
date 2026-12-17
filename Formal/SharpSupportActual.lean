module

public import SharpSupportCost
public import SharpSupportPrelude

@[expose] public section


/-! W02. The actual residual meets the complete set of first-stage
support hypotheses before any use of reflection. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Mark
open ZPlateau Strip Large Arms
open Collapse (Bounded)
open Hessian (W W_false W_true N D)
variable {f g h : Rule} {e X s m l i j x y : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)


include a b c
lemma min_height : 0.068 ≤ height g l/u g :=
  (le_div_iff₀ (upos a.term.sel)).mpr (narrow a b c).1.le

lemma normalized_cost :
    Euler.rawCost (u g) (Large.gap g) (height g l) (α g l) (β g l)
        (Arms.E g l) (meanDefect g l) ≤
      (u g)^3*(Support.R (Large.gap g/u g) (height g l/u g) ((β g l-height g l-Large.gap g)/u g)*
        Support.A (Large.gap g/u g) (height g l/u g) ((α g l-height g l)/u g)
          ((β g l-height g l-Large.gap g)/u g)) := by
  have hp := upos a.term.sel
  have hw := Arms.budget a b c (small_payment a b c) (first_width a b c) (R_bd a.flat.meas l)
    ((R_anti a.flat.meas a.flat.alt l).antitoneOn _)
    (Eventually.of_forall fun _ h => R_box a c h.1)
  exact Support.pay hp c.pos (gap_p a) c.right c.left hw.1 hw.2.1
    (Support.raw_price hp (min_height a b c) (div_pos (gap_p a) hp)
      (small_gap a b c) c.right c.left) hw.2.2

lemma sharp_floor :
    Large.gap g*((height g l+Large.gap g)*β g l*(u g+height g l-β g l+2*Large.gap g)+
      (u g)^3*Support.δ (Large.gap g/u g) (height g l/u g) ((β g l-height g l-Large.gap g)/u g))
      ≤ interface g h l := by
  have hp := upos a.term.sel
  have hs := (cubic_inputs a b c).sharp_shift (β g l/u g) (small_height a b c) (small_gap a b c)
  rw [←sub_div,←sub_div] at hs
  rw [euler_exact a b c,mul_assoc (Large.gap g) ((u g)^3)]
  refine mul_le_mul_of_nonneg_left (le_trans ?_
    (mul_le_mul_of_nonneg_left hs (pow_nonneg hp.le 3))) (gap_p a).le
  apply le_of_eq
  field_simp

set_option maxHeartbeats 600000 in
theorem valid :
    Support.Valid (Large.gap g/u g) (height g l/u g) ((α g l-height g l)/u g)
      ((β g l-height g l-Large.gap g)/u g) := by
  have hp := upos a.term.sel
  have hz := gap_p a
  have hs := small_payment a b c
  have ht := c.floor
  unfold target at ht
  have he := mul_le_mul_of_nonneg_left hs hp.le
  refine ⟨div_pos hz hp,small_gap a b c,min_height a b c,small_height a b c,
    (div_le_div_iff_of_pos_right hp).mpr (by linarith only [first_width a b c]),
    div_pos (by linarith only [c.right]) hp,?_,?_,?_,?_,?_⟩
  · rw [show Support.b (Large.gap g/u g) (height g l/u g) ((β g l-height g l-Large.gap g)/u g) =
        β g l/u g from Euler.raw_b hp,←mul_div_assoc,div_le_div_iff_of_pos_right hp]
    exact second_width a b c
  · field_simp
    linarith only [c.total]
  · have hc := c.bound
    unfold prod at hc
    unfold Euler.W Euler.C
    field_simp
    linarith only [hc,he,ht]
  · unfold Support.C Euler.C
    field_simp
    linarith only [c.cube,he,ht]
  apply le_of_mul_le_mul_left _ (pow_pos hp 3)
  refine le_trans ?_ (normalized_cost a b c)
  have hc := (sharp_floor a b c).trans (euler_upper a b c (first_width a b c) (second_width a b c))
  exact le_of_add_le_add_left (le_of_mul_le_mul_left hc hz)

#print axioms valid
#print axioms normalized_cost
#print axioms sharp_floor
end Colouring.Continuum.Residual.Mark
