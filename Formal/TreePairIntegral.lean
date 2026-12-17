module

public import SharpBorder

@[expose] public section


/-!
C10 and C11. The two adjacent positions in the mean and the middle
positions in the joint moment factor into one-dimensional integrals.
Only the prescribed almost-everywhere law on two low ranks is used.
-/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

private def tailCell (a : I → I) (b : I → ℝ) (p : I × I) :=
  if a p.1 < p.2 then b p.1 else 0
private def headCell (c : I → I) (b : I → ℝ) (p : I × I) :=
  tailCell c b p.swap

variable {g : Rule} {s : I} {a c : I → I} {b : I → ℝ}

private lemma tailCell_int (ha : Measurable a) (hb : Integrable b volume) :
    Integrable (tailCell a b) volume := by
  have hm : MeasurableSet {p : I × I | a p.1 < p.2} :=
    measurableSet_lt (ha.comp measurable_fst) measurable_snd
  exact (hb.comp_fst volume).indicator hm

private lemma headCell_int (hc : Measurable c) (hb : Integrable b volume) :
    Integrable (headCell c b) volume :=
  Measure.measurePreserving_swap.integrable_comp_of_integrable (tailCell_int hc hb)

private lemma tailCell_eq (ha : Measurable a) (hb : Integrable b volume) :
    (∫ p, tailCell a b p) = ∫ i, b i*(1-(a i:ℝ)) := by
  rw [Measure.volume_eq_prod,integral_prod _ (tailCell_int ha hb)]
  apply integral_congr_ae
  filter_upwards with i
  change (∫ x, (Ioi (a i)).indicator (fun _ => b i) x) = _
  rw [integral_indicator measurableSet_Ioi,setIntegral_const,smul_eq_mul,measureReal_def,
    unitInterval.volume_Ioi, ENNReal.toReal_ofReal (sub_nonneg.mpr (a i).2.2),mul_comm]

private lemma headCell_eq (hc : Measurable c) (hb : Integrable b volume) :
    (∫ p, headCell c b p) = ∫ i, b i*(1-(c i:ℝ)) :=
  (integral_prod_swap (μ := (volume : Measure I)) (ν := (volume : Measure I))
    (tailCell c b)).trans (tailCell_eq hc hb)

private lemma unassoc {X : Type} [MeasureSpace X] [SFinite (volume : Measure X)] :
    MeasurePreserving (fun p : I × I × X => ((p.1,p.2.1),p.2.2)) volume volume :=
  MeasurePreserving.symm MeasurableEquiv.prodAssoc volume_preserving_prodAssoc

private lemma factor {X : Type} [MeasureSpace X] [SFinite (volume : Measure X)]
    (v : I × I → ℝ) (w : X → ℝ) :
    (∫ p : I × I × X, v (p.1,p.2.1) * w p.2.2) = (∫ p, v p)*(∫ x, w x) := by
  have h : MeasurePreserving (MeasurableEquiv.prodAssoc.symm : (I × I × X) ≃ᵐ (I × I) × X)
      volume volume := unassoc
  exact (h.integral_comp' (fun p => v p.1 * w p.2)).trans
    (integral_prod_mul (μ := volume) (ν := volume) v w)

theorem marked_mean (ha : Measurable a) (hc : Measurable c)
    (hp : ∀ᵐ p : T, p.2.1 < s → (p.1 < s → (g p = true ↔ a p.2.1 < p.2.2)) ∧
      (p.2.2 < s → (g p = true ↔ c p.2.1 < p.1)))
    (hb : Integrable b volume) (h0 : ∀ i, s ≤ i → b i = 0) :
    (∫ p : T, (b p.1*b p.2.1 + b p.2.1*b p.2.2) * (event g).indicator (1 : T → ℝ) p) =
      (∫ i, b i)*((∫ i, b i*(1-(a i:ℝ)))+(∫ i, b i*(1-(c i:ℝ)))) := by
  have hL : Integrable (fun p : T => b p.1 * tailCell a b p.2) volume :=
    hb.mul_prod (tailCell_int ha hb)
  have hR : Integrable (fun p : T => headCell c b (p.1,p.2.1) * b p.2.2) volume :=
    unassoc.integrable_comp_of_integrable ((headCell_int hc hb).mul_prod hb)
  have he : ∀ᵐ p : T,
      (b p.1*b p.2.1+b p.2.1*b p.2.2)*(event g).indicator (1 : T → ℝ) p =
      b p.1*tailCell a b p.2 + headCell c b (p.1,p.2.1)*b p.2.2 := by
    filter_upwards [hp] with p h
    rw [add_mul]
    congr 1
    · rcases lt_or_ge p.2.1 s with hi|hi
      · rcases lt_or_ge p.1 s with hx|hx
        · simp only [event,indicator,mem_ofPred_eq,Pi.one_apply,(h hi).1 hx,tailCell]
          split <;> simp
        · simp [h0 _ hx]
      · simp [h0 _ hi,tailCell]
    · rcases lt_or_ge p.2.1 s with hi|hi
      · rcases lt_or_ge p.2.2 s with hy|hy
        · simp only [event,indicator,mem_ofPred_eq,Pi.one_apply,(h hi).2 hy,headCell,
            tailCell,Prod.fst_swap,Prod.snd_swap]
          split <;> simp
        · simp [h0 _ hy]
      · simp [h0 _ hi,headCell,tailCell]
  rw [integral_congr_ae he,integral_add hL hR, factor (headCell c b) b,
    Measure.volume_eq_prod,integral_prod_mul b (tailCell a b),tailCell_eq ha hb,headCell_eq hc hb]
  ring

theorem marked_joint (ha : Measurable a) (hc : Measurable c)
    (hp : ∀ᵐ p : T, p.2.1 < s → (p.1 < s → (g p = true ↔ a p.2.1 < p.2.2)) ∧
      (p.2.2 < s → (g p = true ↔ c p.2.1 < p.1)))
    (hb : Integrable b volume) (h0 : ∀ i, s ≤ i → b i = 0) :
    (∫ p : Tree.Quad, (b p.2.1*b p.2.2.1) * (Tree.both (event g)).indicator (1 : Tree.Quad → ℝ) p) =
      (∫ i, b i*(1-(a i:ℝ)))*(∫ i, b i*(1-(c i:ℝ))) := by
  have hl : MeasurePreserving Tree.left volume volume :=
    measurePreserving_snd.comp Tree.rot_pres
  have hr : MeasurePreserving (Prod.snd : Tree.Quad → T) volume volume :=
    measurePreserving_snd
  have he : ∀ᵐ p : Tree.Quad,
      (b p.2.1*b p.2.2.1)*(Tree.both (event g)).indicator (1 : Tree.Quad → ℝ) p =
        headCell c b (p.1,p.2.1)*tailCell a b p.2.2 := by
    filter_upwards [hl.quasiMeasurePreserving.tendsto_ae.eventually hp,
      hr.quasiMeasurePreserving.tendsto_ae.eventually hp] with p hl hr
    rcases lt_or_ge p.2.1 s with hi|hi
    · rcases lt_or_ge p.2.2.1 s with hj|hj
      · have h1 : g (Tree.left p) = true ↔ c p.2.1 < p.1 := (hl hi).2 hj
        have h2 : g p.2 = true ↔ a p.2.2.1 < p.2.2.2 := (hr hj).1 hi
        simp only [Tree.both,event,indicator,mem_inter_iff,mem_preimage,mem_ofPred_eq,
          Pi.one_apply,h1,h2,headCell,tailCell,Prod.fst_swap,Prod.snd_swap]
        split_ifs <;> simp_all
      · simp [h0 _ hj,tailCell]
    · simp [h0 _ hi,headCell,tailCell]
  rw [integral_congr_ae he,factor (headCell c b) (tailCell a b),headCell_eq hc hb,
    tailCell_eq ha hb,mul_comm]

end Colouring.Continuum
#print axioms Colouring.Continuum.marked_mean
#print axioms Colouring.Continuum.marked_joint
