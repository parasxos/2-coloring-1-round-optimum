module

public import TreeCollapseMixed

@[expose] public section


/-! F03. Evaluate an ordered pair with a genuine initial rank in
its second coordinate. The formulas include the charge for all
positive cells, including those outside the common square. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Collapse
open Colouring.Tree

variable {f : Rule} {s : I} {τ : ℝ}

lemma edge_flip (τ : ℝ) (f : Rule) (x y : I) :
    edge τ (flipOuter f) (y,x) = edge τ f (x,y) := by
  change τ*(Y f (x,y)+n f (x,y)) - Y f (x,y)*n f (x,y) -
      (∫ w, bits f (x,y,w)*Y f (y,w)) - (∫ z, bits f (z,x,y)*n f (z,x)) = _
  rw [edge]
  ring

lemma pen_flip (τ : ℝ) (f : Rule) (x y : I) :
    penFn (flipOuter f) τ (y,x) = penFn f τ (x,y) := by
  change max (τ-wR f x-wL f y) 0 = max (τ-wL f y-wR f x) 0
  rw [sub_right_comm]

lemma edge_out (hf : Measurable f) (x y : I) (τ : ℝ) :
    edge τ f (x,y) = τ*n f (x,y) - (∫ z, bits f (z,x,y)*n f (z,x)) +
      ∫ w, cost₂ τ f (x,y,w) := by
  have he := at_pair hf (x,y) τ
  let G := fun z : I => bits f (z,x,y)
  have hg : Bounded G := (bbits hf).comp (measurable_id.prodMk measurable_const)
  have hn := (bn hf).comp (measurable_id.prodMk (measurable_const (a:=x)))
  have hi : PairStep.row PairStep.inward (cost₁ τ f) (x,y) =
      τ*n f (x,y) - ∫ z, bits f (z,x,y) * n f (z,x) := by
    erw [← int_in hf,← integral_const_mul,
      ← integral_sub (hg.int.const_mul _) (hg.mul hn).int]
    apply integral_congr_ae
    filter_upwards with z
    change G z*(τ-n f (z,x)) = τ*G z - G z*n f (z,x)
    ring
  rw [← he,hi,add_comm]
  rfl

structure CrossData (f : Rule) (s : I) (τ : ℝ) : Prop where
  meas : Measurable f
  alt : Alternating f
  price : (s:ℝ) = 1-τ
  cut : s < t f
  response : ∀ᵐ p : T, f p = true ↔ incident f p < τ
  flat : Removal.Flat f s
  last : ∀ᵐ p : T, p.2.1 < t f → p.2.2 < s →
    (f p = true ↔ upperTrace (flipOuter f) p.2.1 < p.1)
  weight : ∀ᵐ x, x < t f → wR f x ≤ 1 - (t f:ℝ)
  income : ∀ᵐ x : I, x < t f → ∀ i : I, 0 < i → i < s → n f (x,i) = wR f x
  middle : ∀ᵐ p : T, p.1 < t f → p.2.2 < q f → p.2.1 < s →
    cost₂ τ f p = penFn f τ (p.1,p.2.2)

lemma cross_data (a : Onset τ f) (hs : (s:ℝ) = 1-τ) :
    CrossData f s τ ∧ CrossData (flipOuter f) s τ := by
  obtain ⟨hl,hr⟩ := a.low_class hs (a.high_rectangle hs)
  have hg := markGood_ae a hs (a.high_rectangle hs)
  refine ⟨⟨a.meas,a.alt,hs,t_above a hs,a.response,hl,hg.mono fun _ h => h.last,
    ?_,incoming_start a hs,middle_price a hs⟩,
    ⟨flipOuter_meas a.meas,flipOuter_alt a.alt,hs,(t_above a hs).trans_le a.orient,
      flipOuter_response a.response,hr,?_,?_,outgoing_start a hs,?_⟩⟩
  · exact Eventually.of_forall fun x _ =>
      wL_upper (flipOuter_meas a.meas) (flipOuter_alt a.alt) x a.cuts.2.1
  · filter_upwards [reverse_outer.quasiMeasurePreserving.ae hg] with p hp
    exact hp.first
  · exact Eventually.of_forall fun x _ => wL_upper a.meas a.alt x a.cuts.1
  · filter_upwards [reverse_outer.quasiMeasurePreserving.ae (middle_price a hs)] with p hp
    intro hx hy hi
    rw [pen_flip]
    have he := hp hy hx hi
    change bits f (p.2.2,p.2.1,p.1)*(τ-(Y f (p.2.1,p.1)+n f (p.2.2,p.2.1))) = _
    rw [add_comm]
    exact he

def positiveRow (f : Rule) (τ : ℝ) (x : I) :=
  ∫ y in Iio (q f), penFn f τ (x,y)

def base (f : Rule) (τ : ℝ) :=
  τ^2 - ((q f:ℝ)-(1-τ))*((t f:ℝ)-(1-τ))

lemma cross_edge (a : CrossData f s τ) :
    ∀ᵐ p : I × I, p.1 < t f → p.2 < s →
      edge τ f p = base f τ - ((q f:ℝ)-(1-τ))*width (flipOuter f) p.1 +
        positiveRow f τ p.1 := by
  have hr := PairStep.outward_mp.quasiMeasurePreserving.ae (a.middle.and a.response)
  have hl := PairStep.inward_mp.quasiMeasurePreserving.ae a.last
  rw [Measure.volume_eq_prod] at hl hr
  have l := a.income.and a.weight
  have r := a.flat.and (volume.ae_ne (0:I))
  filter_upwards [Measure.ae_ae_of_ae_prod hl,Measure.ae_ae_of_ae_prod hr,
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae l,
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae r]
    with p hin hout hx hi
  intro hpt hps
  have hi' : 0 < p.2 := lt_of_le_of_ne p.2.2.1 hi.2.symm
  have hn : n f p = wR f p.1 := hx.1 hpt p.2 hi' hps
  have e₁ : (∫ z, bits f (z,p) * n f (z,p.1)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hin] with z hz
    change bits f (z,p) * n f (z,p.1) = 0
    by_cases h : (z,p) ∈ event f
    · have h' := (hz hpt hps).mp h
      have he : n f (z,p.1) = 0 := after_zero_above (flipOuter_alt a.alt) h' 0
      rw [he,mul_zero]
    rw [bits,indicator_of_notMem h,zero_mul]
  let F := fun w : I => cost₂ τ f (p.1,p.2,w)
  have iF : Integrable F volume := ((bcost₂ a.meas τ).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))).int
  have e₂ : (∫ w in Iio (q f), F w) = positiveRow f τ p.1 := by
    apply setIntegral_congr_ae measurableSet_Iio
    filter_upwards [hout] with w hw
    exact fun h => hw.1 hpt h hps
  have e₃ : (∫ w in (Iio (q f))ᶜ, F w) = (1-(q f:ℝ))*(τ-wR f p.1) := by
    have e : (∫ w in (Iio (q f))ᶜ, F w) = ∫ _ in (Iio (q f))ᶜ, τ-wR f p.1 := by
      apply setIntegral_congr_ae measurableSet_Iio.compl
      filter_upwards [hout,volume.ae_ne (q f)] with w hw hq
      intro he
      have h' : q f < w := lt_of_le_of_ne (le_of_not_gt he) hq.symm
      have h'' : upperTrace f p.2 < w := (hi.1 hi' hps).trans_lt h'
      have hy : Y f (p.2,w) = 0 := after_zero_above a.alt h'' 0
      have hh : incident f (p.1,p.2,w) = wR f p.1 := by
        change n f p + Y f (p.2,w) = _
        rw [hy,hn,add_zero]
      have hmem : (p.1,p.2,w) ∈ event f := hw.2.mpr (hh.trans_lt (by
        linarith only [hx.2 hpt,a.price,show (s:ℝ) < t f from a.cut]))
      unfold F cost₂ price₂
      rw [hh,bits,indicator_of_mem hmem,Pi.one_apply,one_mul]
    rw [e,setIntegral_const,smul_eq_mul,measureReal_compl measurableSet_Iio,probReal_univ,massIio]
  have hfull := integral_add_compl (μ := volume) measurableSet_Iio iF (s := Iio (q f))
  rw [e₂,e₃] at hfull
  rw [edge_out a.meas,e₁,hn,← hfull]
  unfold base width t q
  rw [wR_eq]
  ring

end Colouring.Continuum.Collapse
#print axioms Colouring.Continuum.Collapse.cross_edge
