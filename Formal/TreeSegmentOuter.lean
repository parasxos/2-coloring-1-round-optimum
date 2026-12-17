module

public import TreeSegmentHighBits

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large Hessian
open WeightedLayer (Guard Stable plateauRank plateauLength TerminalData)
open Collapse (Bounded bbits)
open Colouring.Tree (weight)
variable {f g h k : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)
variable {v w : I → ℝ} {τ:ℝ}

namespace Ready
variable (d:Ready f r)

variable {x y : I}
include d
lemma upper_overlap {x y:I} (hx:0<x) (hx':x≠lowerCut f)
    (hy:0<y) (hy':y<1) (ht:y≠lowerCut (flipOuter f))
    (hf:lowerCut f<x → plateauRank f≤upperTrace f x)
    (hh:lowerCut (flipOuter f)<y → plateauRank (flipOuter f)≤upperTrace (flipOuter f) y)
    (he:upperTrace f x≤y) : x < upperTrace (flipOuter f) y := by
  have hl:x≤plateauRank f := by
    refine le_of_not_gt fun h=>hy'.not_ge ?_
    rw [upper_after_cut d.fit.alt (d.closed.trans_lt h)] at he
    exact he
  rcases ht.lt_or_gt with h|h
  · have hu:x≤y:=by
      rcases hx'.lt_or_gt with hq|hq
      · exact hq.le.trans ((lowerCut_le_upperTrace f hx).trans he)
      exact hl.trans ((hf hq).trans he)
    exact (hu.trans_lt h).trans_le (lowerCut_le_upperTrace (flipOuter f) hy)
  exact (hl.trans_lt d.order).trans_le (hh h)

lemma high_outer
    (hx : HighAt (flipOuter f) x) (hy : HighAt f y) :
    outer f x y = KH f-1 := by
  let G := fun p : I×I => W f x p.1 p.2
  let R := fun p : I×I => W f p.1 p.2 y
  have hg : Integrable G volume := ((Collapse.bbits d.fit.meas).comp (by fun_prop)).int
  have hr : Integrable R volume := ((Collapse.bbits d.fit.meas).comp (by fun_prop)).int
  have ms : MeasurePreserving (Prod.swap : I×I → I×I) volume volume :=
    Measure.measurePreserving_swap
  have he : (∫ p, G p) = ∫ z, (upperTrace (flipOuter f) z:ℝ) := by
    rw [← ms.integral_comp MeasurableEquiv.prodComm.measurableEmbedding]
    exact (hx.integral (flipOuter_meas d.fit.meas)).1
  have hd : (∫ p : I×I, (R p+G p)-1) = KH f-1 := by
    erw [integral_sub (hr.add hg : Integrable (fun p => R p + G p) volume) (integrable_const _),integral_add hr hg,he,
      show (∫ p, R p) = _ from (hy.integral d.fit.meas).1,integral_const,probReal_univ,one_smul]
    rfl
  rw [← hd]
  apply integral_congr_ae
  filter_upwards [ms.quasiMeasurePreserving.ae hx.right,hy.right,
    Measure.quasiMeasurePreserving_fst.ae ((volume.ae_ne (0:I)).and
      ((volume.ae_ne (lowerCut f)).and d.floor)),
    Measure.quasiMeasurePreserving_snd.ae ((volume.ae_ne (0:I)).and ((volume.ae_ne (1:I)).and
      ((volume.ae_ne (lowerCut (flipOuter f))).and d.band_flip)))] with p hl hr' hp hn
  unfold G R
  by_cases hc : f (p.1,p.2,y) = true
  · rw [W_one hc]; ring
  have he' : upperTrace f p.1 ≤ p.2 := le_of_not_gt (mt hr'.mpr hc)
  have he:= d.upper_overlap (lt_of_le_of_ne p.1.2.1 hp.1.symm) hp.2.1
    (lt_of_le_of_ne p.2.2.1 hn.1.symm) (lt_of_le_of_ne p.2.2.2 hn.2.1) hn.2.2.1 hp.2.2 hn.2.2.2 he'
  have hb : f (x,p.1,p.2) = true := hl.mpr he
  rw [W_one hb]; ring

#print axioms high_outer
end Ready

end Colouring.Continuum.Residual.Arms.Swap
