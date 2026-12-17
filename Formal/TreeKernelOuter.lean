module

public import TreeKernelHigh

@[expose] public section


/-! The two crossing terminal events cover the free square: outside the
right event the second free rank exceeds t, and the first one is below M. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Hessian
open ZPlateau

variable {f g : Rule} {e X s m x y : I}

lemma high_outer (a : Selected f) (ht : t f < q f)
    (hu : upperCut f < upperCut (flipOuter f))
    (hx : HighAt (flipOuter f) x) (hy : HighAt f y) :
    outer f x y = KH f-1 := by
  let G := fun p : I×I => W f x p.1 p.2
  let R := fun p : I×I => W f p.1 p.2 y
  have hg : Integrable G volume := ((Collapse.bbits a.meas).comp (by fun_prop)).int
  have hr : Integrable R volume := ((Collapse.bbits a.meas).comp (by fun_prop)).int
  have ms : MeasurePreserving (Prod.swap : I×I → I×I) volume volume :=
    Measure.measurePreserving_swap
  have he : (∫ p, G p) = ∫ z, (upperTrace (flipOuter f) z:ℝ) := by
    rw [← ms.integral_comp MeasurableEquiv.prodComm.measurableEmbedding]
    exact (hx.integral (flipOuter_meas a.meas)).1
  have hd : (∫ p : I×I, (R p+G p)-1) = KH f-1 := by
    erw [integral_sub (hr.add hg : Integrable (fun p => R p + G p) volume) (integrable_const _),integral_add hr hg,he,
      show (∫ p, R p) = _ from (hy.integral a.meas).1,integral_const,probReal_univ,one_smul]
    rfl
  rw [← hd]
  apply integral_congr_ae
  filter_upwards [ms.quasiMeasurePreserving.ae hx.right,hy.right,
    Measure.quasiMeasurePreserving_fst.ae (volume.ae_ne (0:I)),
    Measure.quasiMeasurePreserving_snd.ae (volume.ae_ne (1:I))] with p hl hr' hp hn
  unfold G R
  by_cases hc : f (p.1,p.2,y) = true
  · rw [W_one hc]; ring
  have he' : upperTrace f p.1 ≤ p.2 := le_of_not_gt (mt hr'.mpr hc)
  have ht' : lowerCut (flipOuter f) < p.2 := (show lowerCut (flipOuter f) < lowerCut f from ht).trans_le
    ((lowerCut_le_upperTrace f (lt_of_le_of_ne p.1.2.1 (Ne.symm hp))).trans he')
  have hm := (upper_le_plateau _).trans (trace_lower_plateau (flipOuter_meas a.meas)
    (flipOuter_alt a.alt) (flipOuter_minimal a.meas a.min) ht')
  have hL : (p.1:ℝ) ≤ upperCut f := by
    by_contra! h
    rw [upper_after_cut a.alt h] at he'
    exact hn (le_antisymm p.2.2.2 he')
  have hb : f (x,p.1,p.2) = true := hl.mpr ((hL.trans_lt hu).trans_le hm)
  rw [W_one hb]; ring

lemma high_mean (hf : Measurable f) (hx : HighAt f x) (hx' : HighAt (flipOuter f) x) :
    m₁ f x = KH f + (∫ z, D f z x) := by
  have he : (∫ z, D f x z) = ∫ z, (upperTrace (flipOuter f) z:ℝ) :=
    (hx'.integral (flipOuter_meas hf)).2
  rw [m₁,he,(hx.integral hf).2,KH,add_comm (∫ z, (upperTrace (flipOuter f) z:ℝ))]

lemma high_Z (hf : Measurable f) (h : ∀ᵐ z, f (x,z,y) = true) :
    Z f x y = 1-(∫ z, D f z x)-(∫ z, D f z y) := by
  have hi : Integrable (fun z => N f x z) volume := ((N_bd hf).comp (show Measurable (fun z : I => (x,z)) by fun_prop)).int
  have hi' : Integrable (fun z => D f z y) volume := ((D_bd hf).comp (show Measurable (fun z : I => (z,y)) by fun_prop)).int
  have he : (∫ z, (1:ℝ)-N f x z-D f z y) = 1-(∫ z, D f z x)-(∫ z, D f z y) := by
    erw [integral_sub ((integrable_const (1:ℝ)).sub hi) hi',integral_sub (integrable_const _) hi,
      N_D hf,integral_const,probReal_univ,one_smul]
  rw [← he]
  apply integral_congr_ae
  filter_upwards [h] with z hz
  rw [W_one hz,one_mul]

def terminalCost (f : Rule) :=
  aCut f+bCut f-aCut f*bCut f-(aCut f)^2-(bCut f)^2-upperExtra f-upperExtra (flipOuter f)+2+KH f

lemma high_F (a : Terminal f m) (table : TradeTable f s m)
    (ht : t f < q f) (hu : upperCut f < upperCut (flipOuter f)) :
    ∀ᵐ p : I×I, m < p.1 → m < p.2 →
      F₂ f p.1 p.2 + m₁ f p.1 + m₁ f p.2 = terminalCost f := by
  filter_upwards [table_sections table,Measure.quasiMeasurePreserving_fst.ae (regular_high a),
    Measure.quasiMeasurePreserving_snd.ae (regular_high a)] with p hp hx hy
  intro l r
  let hf := a.sel.meas
  have he := hp.mono fun z hz => hz.2.2.2 l r
  have hD := he.mono fun _ hz => hz.1
  have hN : ∀ᵐ z, flipOuter f (p.2,p.1,z) = true ↔ highRank f < z :=
    he.mono fun _ hz => hz.2.1
  have hn : N f p.1 p.2 = aCut f := degree_tail (flipOuter_meas hf) hN
  have hd : D f p.1 p.2 = bCut f := degree_tail hf hD
  have hc : charge (flipOuter f) p.2 p.1 = (aCut f)^2 + upperExtra f :=
    high_charge (f:=flipOuter f) (hx l).1 (flipOuter_meas hf) (flipOuter_alt a.sel.alt) hN
  rw [F₂,K,hd,hn,hc,high_charge (hy r).2 hf a.sel.alt hD,
    high_Z hf (he.mono fun _ hz => hz.2.2),high_outer a.sel ht hu (hx l).2 (hy r).1,
    high_mean hf (hx l).1 (hx l).2,high_mean hf (hy r).1 (hy r).2,terminalCost]
  ring

end Colouring.Continuum.Hessian
