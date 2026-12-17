module

public import TreeEulerData
public import TreeKernelCommon

@[expose] public section


/-! R10. A marker in the intermediate band counts two exterior changes
and the two occurrences of the shared pair in the directed objective. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Mark
open Hessian Stripe
open Collapse (Bounded)

variable {h : Rule} (hh : Measurable h)

def localPay (h : Rule) (p : Pair) :=
  N h p.1 p.2*(1-D h p.1 p.2)
def sidePay (h : Rule) (x : I) (p : Pair) :=
  W h x p.1 p.2*(1-D h p.1 p.2)-N h p.1 p.2*W h p.1 p.2 x
def centerPay (h : Rule) (x : I) :=
  (∫ y, localPay h (x,y)) + ∫ y, localPay h (y,x)

include hh
lemma localPay_bd : Bounded (localPay h) :=
  (N_bd hh).mul ((Bounded.const _).sub (D_bd hh))

lemma sidePay_bd : Bounded (fun v:I×Pair => sidePay h v.1 v.2) :=
  ((Collapse.bbits hh).mul ((Bounded.const _).sub ((D_bd hh).comp measurable_snd))).sub
    (((N_bd hh).comp measurable_snd).mul ((Collapse.bbits hh).comp
      (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_fst))))

lemma centerPay_bd : Bounded (centerPay h) :=
  (localPay_bd hh).row.add ((localPay_bd hh).comp measurable_swap).row

lemma mean_left (x : I) :
    (∫ p, Stripe.center h x p) = ∫ y, N h x y := by
  rw [Measure.volume_eq_prod,integral_prod_symm _ (Stripe.center_bit hh x).bd.int]
  unfold Stripe.center
  simp only [N_integral hh]

lemma mean_right (x : I) :
    (∫ p, Stripe.right h x p) = ∫ y, N h y x := by
  rw [Measure.volume_eq_prod,integral_prod_symm _ (Stripe.right_bit hh x).bd.int]
  unfold Stripe.right
  simp only [N_integral hh]

lemma center_field (x : I) :
    centerPay h x = (∫ p, Stripe.center h x p)+(∫ p, Stripe.right h x p)-
      (hit (Stripe.center h x) (fun v => Stripe.left h x v.2)+hit (Stripe.right h x) (fun v => Stripe.center h x v.2)) := by
  rw [mean_left hh,mean_right hh,hit_both (Stripe.center_bit hh x) (Stripe.left_bit hh x),
    hit_both (Stripe.right_bit hh x) (Stripe.center_bit hh x)]
  simp only [col,row,Stripe.center,Stripe.left,Stripe.right,N_integral hh,D_integral hh]
  have hN := ((N_bd hh).comp (measurable_const (a:=x) |>.prodMk (measurable_id (α:=I))))
  have hN' := ((N_bd hh).comp ((measurable_id (α:=I)).prodMk (measurable_const (a:=x))))
  have hD := ((D_bd hh).comp (measurable_const (a:=x) |>.prodMk (measurable_id (α:=I))))
  have hD' := ((D_bd hh).comp ((measurable_id (α:=I)).prodMk (measurable_const (a:=x))))
  simp only [centerPay,localPay,mul_sub,mul_one]
  erw [integral_sub hN.int (hN.mul hD).int,integral_sub hN'.int (hN'.mul hD').int]
  simp only [id_eq]
  ring

lemma side_field (x : I) :
    (∫ p, sidePay h x p) = (∫ p, Stripe.left h x p)-
      (hit (Stripe.left h x) (bits h)+(∫ v:T, bits h v * Stripe.right h x v.2)) := by
  rw [hit_row (Stripe.left_bit hh x) (Collapse.bbits hh),right_charge hh (Stripe.right_bit hh x)]
  have he (p : Pair) : (∫ z, bits h (p.1,p.2,z)) = D h p.1 p.2 := D_integral hh _ _
  have hl := (Stripe.left_bit hh x).bd
  have hr := (Stripe.right_bit hh x).bd
  simp only [he,sidePay,mul_sub,mul_one,Stripe.left,Stripe.right]
  erw [integral_sub (hl.sub (hl.mul (D_bd hh))).int ((N_bd hh).mul hr).int,
    integral_sub hl.int (hl.mul (D_bd hh)).int]
  simp only [Stripe.left,Stripe.right]
  ring

theorem single (x : I) :
    Tree.clone 1 (event h) x = centerPay h x + ∫ p, sidePay h x p := by
  rw [← score_orig hh,center_field hh,side_field hh,Stripe.score]
  ring

#print axioms single
end Colouring.Continuum.Residual.Mark
