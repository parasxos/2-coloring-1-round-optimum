module

public import TreeSwapRegions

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

private lemma slice {S:Set Pair} (hs:MeasurableSet S) (F G:Stripe.Table) :
    (∫ v,S.indicator F v*G v)=∫ v in S,F v*G v := by
  rw [← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with v
  by_cases hv:v∈S <;> simp [hv]

private lemma slice₂ {S U:Set Pair} {F G K:Stripe.Table} (hs:MeasurableSet S) (hu:MeasurableSet U)
    (hf:Bounded F) (hg:Bounded G) (hk:Bounded K) :
    (∫ v,(S.indicator F v+U.indicator G v)*K v)=
      (∫ v in S,F v*K v)+(∫ v in U,G v*K v) := by
  simp only [add_mul]
  rw [integral_add ((hf.indicator hs).mul hk).int ((hg.indicator hu).mul hk).int,
    slice hs,slice hu]

private lemma slice₃ {S U V:Set Pair} {F G H K:Stripe.Table}
    (hs:MeasurableSet S) (hu:MeasurableSet U) (hv:MeasurableSet V)
    (hf:Bounded F) (hg:Bounded G) (hh:Bounded H) (hk:Bounded K) :
    (∫ v,(S.indicator F v+U.indicator G v+V.indicator H v)*K v)=
      (∫ v in S,F v*K v)+(∫ v in U,G v*K v)+(∫ v in V,H v*K v) := by
  simp_rw [add_mul (_ + _) _ _]
  rw [integral_add (((hf.indicator hs).add (hg.indicator hu)).mul hk).int
    ((hh.indicator hv).mul hk).int,slice₂ hs hu hf hg hk,slice hv]

private lemma neg_bd {F:Stripe.Table} (hf:Bounded F) : Bounded (fun v => -F v) := by
  simpa only [neg_one_mul] using (Bounded.const (-1)).mul hf

def core (h:Rule) (A B:Tables) (T:Plan) (v:Pair) :=
  -T.L v*lCost h A v + -T.R v*rCost h A v + (1-T.C v)*cCost B v

def link (h:Rule) (A B:Tables) (T:Plan) (v:Pair) :=
  (T.X v.1-1)*lCost h A v + T.Y v.1*cCost B v

lemma score_parts (hh:Measurable h) (ht:Valid g l T)
    (hb:∀ᵐ v:Pair,Change g l w T A B v) :
    B.score h-A.score h=(∫ v in J g l ×ˢ J g l, core h A B T v)+
      (∫ v in J g l ×ˢ Strip.band g,link h A B T v)+
      (∫ v in Strip.band g ×ˢ Strip.band g,(T.b-1)*lCost h A v)+
      (∫ v in (J g l ∪ E₁ l w) ×ˢ E₁ l w,(-1)*rCost h A v)+
      (∫ v in E₁ l w ×ˢ (J g l ∪ Strip.band g),cCost B v) := by
  have hr : MeasurableSet (J g l) := measurableSet_Ioo
  have he : MeasurableSet (E₁ l w) := measurableSet_Ioo
  have hx : MeasurableSet (Strip.band g) := measurableSet_Ioo
  have il := l_bd hh A
  have ir := r_bd hh A
  have ic := c_bd B
  have hL := slice₃ (hr.prod hr) (hr.prod hx) (hx.prod hx)
    (neg_bd ht.left.bd) ((ht.xi.comp measurable_fst).sub (Bounded.const 1)) (Bounded.const (T.b-1)) il
  have hR := slice₂ (hr.prod hr) ((hr.union he).prod he)
    (neg_bd ht.right.bd) (Bounded.const (-1)) ir
  have hC := slice₃ (hr.prod hr) (hr.prod hx) (he.prod (hr.union hx))
    ((Bounded.const 1).sub ht.center.bd) (ht.yi.comp measurable_fst) (Bounded.const 1) ic
  rw [← integral_congr_ae (hb.mono (fun v h => congrArg (· * lCost _ A v) h.L))] at hL
  rw [← integral_congr_ae (hb.mono (fun v h => congrArg (· * rCost _ A v) h.R))] at hR
  rw [← integral_congr_ae (hb.mono (fun v h => congrArg (· * cCost B v) h.C))] at hC
  simp only [one_mul] at hC
  have u := ((neg_bd ht.left.bd).mul il)
  have v := ((neg_bd ht.right.bd).mul ir)
  have y := ((Bounded.const 1).sub ht.center.bd).mul ic
  have t := ((ht.xi.comp measurable_fst).sub (Bounded.const 1)).mul il
  have r := (ht.yi.comp measurable_fst).mul ic
  unfold core link
  rw [score_change hh,hL,hR,hC,integral_add (u.add v).int.integrableOn y.int.integrableOn,
    integral_add u.int.integrableOn v.int.integrableOn,integral_add t.int.integrableOn r.int.integrableOn]
  ring

#print axioms score_parts
end Colouring.Continuum.Residual.Arms.Swap
