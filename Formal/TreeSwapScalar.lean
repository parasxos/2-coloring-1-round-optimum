module

public import TreeSwapExistingPair

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large Hessian
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l w : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n) (d : Regime g h l)
variable {A B:Tables} {T:Plan}

/-! A simultaneous move in all three positions. Change the sides
first and the central block last. -/

def lCost (h:Rule) (A:Tables) (v:Pair) :=
  1-D h v.1 v.2-Stripe.col A.C v.1
def rCost (h:Rule) (A:Tables) (v:Pair) :=
  1-N h v.1 v.2-Stripe.row A.C v.2
def cCost (B:Tables) (v:Pair) :=
  1-Stripe.col B.R v.1-Stripe.row B.L v.2

lemma l_bd (hh:Measurable h) (A:Tables) : Bounded (lCost h A) :=
  ((Bounded.const _).sub (D_bd hh)).sub ((Stripe.col_bd A.center).comp measurable_fst)
lemma r_bd (hh:Measurable h) (A:Tables) : Bounded (rCost h A) :=
  ((Bounded.const _).sub (N_bd hh)).sub ((Stripe.row_bd A.center).comp measurable_snd)
lemma c_bd (B:Tables) : Bounded (cCost B) :=
  ((Bounded.const _).sub ((Stripe.col_bd B.right).comp measurable_fst)).sub
    ((Stripe.row_bd B.left).comp measurable_snd)

private lemma combine {F H K:Stripe.Table} (hf:Bounded F) (hh:Bounded H) (hk:Bounded K) :
    (∫ v,F v*(1-H v-K v))=(∫ v,F v)-(∫ v,H v*F v)-(∫ v,F v*K v) := by
  rw [← integral_sub hf.int (hh.mul hf).int,← integral_sub (hf.sub (hh.mul hf)).int (hf.mul hk).int]
  apply integral_congr_ae
  filter_upwards with v
  ring

private lemma left (hh:Measurable h) (A B:Tables) :
    (∫ v,B.L v*lCost h A v) = (∫ v,B.L v) - Stripe.hit A.C (fun p => B.L p.2)
      -Stripe.hit B.L (bits h) := by
  have he := Stripe.hit_row B.left (Collapse.bbits hh)
  simp only [Collapse.int_out hh] at he
  rw [he,Stripe.hit_col A.center B.left]
  unfold lCost
  simp_rw [sub_right_comm (1:ℝ) (D h _ _)]
  exact combine B.left.bd ((Stripe.col_bd A.center).comp measurable_fst) (D_bd hh)

private lemma right (hh:Measurable h) (A B:Tables) :
    (∫ v,B.R v*rCost h A v) = (∫ v,B.R v) - (∫ p:Colouring.Continuum.T, bits h p*B.R p.2)
      -Stripe.hit B.R (fun p => A.C p.2) := by
  rw [Stripe.right_charge hh B.right,Stripe.hit_row B.right (A.center.bd.comp measurable_snd)]
  exact combine B.right.bd (N_bd hh) ((Stripe.row_bd A.center).comp measurable_snd)

private lemma center (A B:Tables) :
    (∫ v,A.C v*cCost B v) = (∫ v,A.C v)-Stripe.hit B.R (fun p => A.C p.2)
      -Stripe.hit A.C (fun p => B.L p.2) := by
  rw [Stripe.hit_col B.right A.center,Stripe.hit_row A.center (B.left.bd.comp measurable_snd)]
  exact combine A.center.bd ((Stripe.col_bd B.right).comp measurable_fst) ((Stripe.row_bd B.left).comp measurable_snd)

lemma score_change (hh:Measurable h) (A B:Tables) :
    B.score h-A.score h=(∫ v,(B.L v-A.L v)*lCost h A v)+
      (∫ v,(B.R v-A.R v)*rCost h A v)+(∫ v,(B.C v-A.C v)*cCost B v) := by
  simp only [sub_mul]
  rw [integral_sub (B.left.bd.mul (l_bd hh A)).int (A.left.bd.mul (l_bd hh A)).int,
    integral_sub (B.right.bd.mul (r_bd hh A)).int (A.right.bd.mul (r_bd hh A)).int,
    integral_sub (B.center.bd.mul (c_bd B)).int (A.center.bd.mul (c_bd B)).int,
    left hh,left hh,right hh,right hh,center,center]
  unfold Tables.score Stripe.score
  ring

#print axioms score_change
end Colouring.Continuum.Residual.Arms.Swap
