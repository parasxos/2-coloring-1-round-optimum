module

public import SharpMatchLimit
public import StrictMatchTop

@[expose] public section


/-! K07. Extend the lowest strip and compare its score with the
one-sided trace before any reset. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large Colouring.Tree
variable {g h: Rule} {r l i d w x y: I} {p: Blocks}
variable (a:Source g r)
open WeightedLayer (plateauLength)
open scoped Topology


def capGain (g:Rule) (r:I) (x:ℝ) :=
  x^2*((coreK g r*coreD g-WeightedLayer.total g)/2-coreK g r*x/3)

def capRate (g:Rule) (r:I) (x:ℝ) :=
  let b:=plateauLength (flipOuter g)
  b*(coreK g r*(coreD g-b)-WeightedLayer.total g)+
    x*((coreK g r*coreD g-WeightedLayer.total g)/2-coreK g r*b-coreK g r*x/3)

lemma capRate_eq (g:Rule) (r:I) (x:ℝ) :
    capGain g r (plateauLength (flipOuter g)+x)-capGain g r (plateauLength (flipOuter g)) =
      x*capRate g r x := by
  unfold capGain capRate
  ring

variable (c:Fresh g h r l p)
  (ho:WeightedLayer.Stable g r)
  (hb:0<plateauLength (flipOuter g))
include a c ho hb
lemma integrated_gain (hd:cEdge g r≤d) (hu:d<σ l) :
    capGain g r (plateauLength (flipOuter g)+((σ l:ℝ)-d)) -
      capGain g r (plateauLength (flipOuter g)) ≤
    ∫ w in Ioo d (σ l), facePrice g r w-basePrice g r w := by
  obtain ⟨w,hr,hv⟩ := c.blocks.last
  have he : (w:ℝ)-(σ l:ℝ)=plateauLength (flipOuter g) := by rw [hr,unitInterval.coe_symm_eq];ring
  have hw : σ l < w := show (σ l:ℝ) < w from sub_pos.mp (hb.trans_eq he.symm)
  have k : Slab p l (σ l) w := ⟨le_rfl,hw,
    Eventually.of_forall fun _ h h' => (h.not_gt h').elim,hv⟩
  have hi := trial_meas a.pins.state.alt c.meas d w
  have h₁ := (top_comparison a c ho hw hv hi (trial_support a c hd w)).1
  have h₂ := slab_score a c k
  have h₃ := slab_score_cross a hi ((a.pins.order.trans a.qedge).le.trans hd)
    (hu.trans hw).le (hd.trans (hu.trans hw).le) (trial_entry a c hd w) (trial_single a hd (hu.trans hw) h)
  have hg:=a.pins.state.meas
  have ht:accrued g g r (σ l) = accrued g g r d + ∫ y in Ioo d (σ l),facePrice g r y := by
    rw [accrued,accrued,interval_actual hg,interval_actual hg,
      split_interval (face_integrable hg r) ((a.pins.order.trans a.qedge).le.trans hd) hu.le]
  rw [unchanged a c le_rfl,he] at h₂
  rw [trial_unchanged a c hu.le,show (w:ℝ)-d=plateauLength (flipOuter g)+((σ l:ℝ)-d)
    by linarith only [he]] at h₃
  rw [integral_sub (face_integrable hg r).integrableOn (price_prim_int g r).integrableOn,
    price_prim a hu.le]
  unfold capGain
  linarith only [h₁,h₂,h₃,ht]

lemma sample_gain (hd:cEdge g r≤d) (hu:d<σ l) :
    ∃ x ∈ Ioo d (σ l), capRate g r ((σ l:ℝ)-d) - ((σ l:ℝ)-d) ≤ facePrice g r x-basePrice g r x := by
  by_contra! h
  have hh : (∫ x in Ioo d (σ l), facePrice g r x-basePrice g r x) ≤
      ∫ _ in Ioo d (σ l), capRate g r ((σ l:ℝ)-d) - ((σ l:ℝ)-d) :=
    setIntegral_mono_on ((face_integrable a.pins.state.meas r).sub (price_prim_int g r)).integrableOn
      (integrable_const _) measurableSet_Ioo (fun x hx => (h x hx).le)
  rw [setIntegral_const,smul_eq_mul,massIoo hu.le,mul_sub,← capRate_eq] at hh
  have he := (integrated_gain a c ho hb hd hu).trans hh
  exact (sub_lt_self _ (mul_self_pos.mpr (sub_ne_zero.mpr ((show (d:ℝ) < σ l from hu).ne')))).not_ge he

theorem lower_trace_of (hl : (l:ℝ) < coreF g r) :
    plateauLength (flipOuter g)*(coreK g r*(coreD g-plateauLength (flipOuter g))-WeightedLayer.total g)
      ≤ billTrace g r l-basePrice g r (σ l) := by
  have hh : cEdge g r < σ l := by
    change (cEdge g r:ℝ)<1-(l:ℝ)
    rw [a.edge];unfold coreF at hl;linarith
  obtain ⟨z,_,hz,hz'⟩ := exists_seq_strictMono_tendsto' hh
  choose v hv hv' using fun n => sample_gain a c ho hb (hz n).1.le (hz n).2
  have h : Approach v (σ l) := ⟨fun n => (hv n).2,
    tendsto_of_tendsto_of_tendsto_of_le_of_le hz' tendsto_const_nhds
      (fun n => (hv n).1.le) (fun n => (hv n).2.le)⟩
  have hd : Tendsto (fun n => (σ l:ℝ)-(z n:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,sub_self] using (tendsto_const_nhds (x:=(σ l:ℝ))).sub
      (continuous_subtype_val.continuousAt.tendsto.comp hz')
  have hf := ((show Continuous (capRate g r) by unfold capRate; fun_prop).continuousAt.tendsto.comp hd).sub hd
  have hb' := (show Continuous (basePrice g r) by unfold basePrice; fun_prop).continuousAt.tendsto.comp h.tends
  have ht := le_of_tendsto_of_tendsto' hf
    ((limit_face a.pins.state.meas a.pins.state.alt r h).sub hb') hv'
  simpa only [capRate,zero_mul,add_zero,sub_zero] using ht

omit hb in
theorem lower_trace (hsize:(l:ℝ)<coreF g r) (hb:0<plateauLength (flipOuter g))
    (hb':plateauLength (flipOuter g)*coreK g r<coreK g r*coreD g-WeightedLayer.total g) :
    0<billTrace g r l-basePrice g r (σ l) :=
  (mul_pos hb (by linarith only [hb'] : 0<coreK g r*(coreD g-plateauLength (flipOuter g))-WeightedLayer.total g)).trans_le
    (lower_trace_of a c ho hb hsize)

#print axioms lower_trace
end Colouring.Continuum.Residual.Arms.Step
