module

public import StrictEulerPrice

@[expose] public section


/-! R10. An exact budget inequality retaining both signed trace corrections. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)


include a c
lemma first_eval : (∫ y in leftSet g l,first g l y) =
    β g l*((α g l-height g l)*(cols g l+Large.gap g)) -
      E g l*(cols g l+Large.gap g) - paidL g l := by
  let V := cols g l+Large.gap g
  let D := fun y => α g l-nA g l y
  let P := fun y => (nA g l y-height g l)*leftCost g l y
  have hd : Integrable D volume := (Bounded.sub (Bounded.const _) (nA_bd a.flat.meas l)).int
  have hp : Integrable P volume := (((nA_bd a.flat.meas l).sub (Bounded.const _)).mul
    (left_bd a.flat.meas l)).int
  have he (y:I) : first g l y=(α g l-height g l)*V-D y*V-P y := by
    unfold first P D V leftCost;ring
  have hi : Integrable (fun y => (α g l-height g l)*V-D y*V) volume :=
    (integrable_const _).sub (hd.mul_const _)
  simp_rw [he]
  rw [integral_sub hi.integrableOn hp.integrableOn,
    integral_sub (integrable_const _) (hd.mul_const _).integrableOn,setIntegral_const,
    smul_eq_mul,H_mass (β_pos a c).le (β_cap _ _),integral_mul_const,
    show (∫ y in leftSet g l,D y) = E g l from slack a c]
  rfl

lemma last_eval : (∫ x in rightSet g l,last g l x) =
    α g l*((β g l-height g l-Large.gap g)*rows g l) -
      E g l*rows g l - paidR g l := by
  let V := rows g l
  let D := fun x => β g l-M g l x
  let P := fun x => (M g l x-height g l-Large.gap g)*rightCost g l x
  have hd : Integrable D volume := (Bounded.sub (Bounded.const _) (M_bd a.flat.meas l)).int
  have hp : Integrable P volume := ((((M_bd a.flat.meas l).sub (Bounded.const _)).sub
    (Bounded.const _)).mul (right_bd a.flat.meas l)).int
  have he (x:I) : last g l x=(β g l-height g l-Large.gap g)*V-D x*V-P x := by
    unfold last P D V rightCost;ring
  have hi : Integrable (fun x => (β g l-height g l-Large.gap g)*V-D x*V) volume :=
    (integrable_const _).sub (hd.mul_const _)
  simp_rw [he]
  rw [integral_sub hi.integrableOn hp.integrableOn,
    integral_sub (integrable_const _) (hd.mul_const _).integrableOn,setIntegral_const,
    smul_eq_mul,H_mass (α_pos c).le (α_cap _ _),integral_mul_const,
    show (∫ x in rightSet g l,D x) = E g l from right_slack a c]
  rfl

include b
theorem fund {S:ℝ} (hs:S*Large.gap g^2 ≤ bCut f*(Large.gap g-bCut f))
    (hα:height g l+Large.gap g ≤ α g l) :
    paidL g l+paidR g l+K₀ g l*E g l ≤ W₀ g l S := by
  have he := charges a b c hα
  rw [first_eval a c,last_eval a c,show rows g l=u g+height g l-α g l from by rw [α,height_id];ring,
    show cols g l=u g+height g l-β g l from by rw [β,height_id];ring,
    show dM g l=α g l*β g l-E g l from (sub_sub_cancel _ _).symm] at he
  have hu := mul_le_mul_of_nonneg_left hs (upos a.term.sel).le
  have hf := c.floor
  unfold target at hf
  unfold K₀ Euler.rawK W₀ Euler.rawW
  linarith only [hu,hf,he]

#print axioms fund


end Colouring.Continuum.Residual.Arms
