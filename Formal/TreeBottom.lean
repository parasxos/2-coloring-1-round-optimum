module

public import TreeEndpoint
public import SharpBorder
public import Full

@[expose] public section


/-!
C04. One-sided endpoint identity for compressed contact rules.
The two exterior collisions vanish by the response criterion.
The remaining collisions use the exterior lengths wL and wR.
-/

open MeasureTheory Set Filter
open scoped unitInterval Topology

noncomputable section
namespace Colouring.Continuum
open Colouring.Tree

def wL (f : Rule) (i : I) := ∫ y, L f i y
def wR (f : Rule) (i : I) := ∫ y, R f i y

lemma wR_eq (f : Rule) : wR f = wL (flipOuter f) := rfl

variable {f : Rule} {τ : ℝ}

lemma wL_meas (hf : Measurable f) (ha : Alternating f) : Measurable (wL f) :=
  (show Measurable (Function.uncurry (L f)) from
    measurable_const.indicator (leftLow_meas hf ha)).stronglyMeasurable.integral_prod_right.measurable

lemma wR_meas (hf : Measurable f) (ha : Alternating f) : Measurable (wR f) :=
  wL_meas (flipOuter_meas hf) (flipOuter_alt ha)

lemma wL_box (hf : Measurable f) (ha : Alternating f) (x : I) : wL f x ∈ Icc (0:ℝ) 1 := by
  have h : MeasurableSet {y | (x,y) ∈ leftLow f} :=
    (leftLow_meas hf ha).preimage (measurable_const.prodMk measurable_id)
  change (∫ y, ({y | (x,y) ∈ leftLow f} : Set I).indicator (1 : I → ℝ) y) ∈ _
  rw [integral_indicator_one h]
  exact ⟨measureReal_nonneg,measureReal_le_one⟩

lemma wR_box (hf : Measurable f) (ha : Alternating f) (x : I) : wR f x ∈ Icc (0:ℝ) 1 :=
  wL_box (flipOuter_meas hf) (flipOuter_alt ha) x

private abbrev Y := Fin 3 → I
private abbrev val (p : Y → Bool) := ∫ y, bit (p y)
private abbrev vec (y : Y) : T := (y 0,y 1,y 2)

private lemma bridge {u : Y → T} (hu : MeasurePreserving u volume volume)
    {p : Y → Bool} {v : T → ℝ} (hv : Measurable v) (hb : ∀ x, v x ∈ Icc (0:ℝ) 1)
    (h : ∀ᵐ y, bit (p y) = v (u y)) :
    val p = ∫ x, ∫ y, ∫ z, v (x,y,z) := by
  have hi {X : Type} [MeasureSpace X] [IsFiniteMeasure (volume : Measure X)]
      {g : X → ℝ} (hg : Measurable g) (hg' : ∀ x, g x ∈ Icc (0:ℝ) 1) :
      Integrable g volume :=
    Integrable.of_bound hg.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hg' x).1]; exact (hg' x).2)
  change (∫ y, bit (p y)) = _
  rw [integral_congr_ae h, ← integral_map hu.aemeasurable hv.aestronglyMeasurable,hu.map_eq,
    Measure.volume_eq_prod,integral_prod _ (hi hv hb)]
  apply integral_congr_ae
  filter_upwards with x
  have hm : Measurable (fun p : I × I => v (x,p)) := hv.comp (measurable_const.prodMk measurable_id)
  rw [Measure.volume_eq_prod,integral_prod _ (hi hm fun p => hb _)]

private lemma ae_pos (i : Fin 3) : ∀ᵐ y : Y, 0 < y i := by
  have h : MeasurePreserving (fun y : Y => y i) volume volume := measurePreserving_eval _ _
  filter_upwards [h.quasiMeasurePreserving.tendsto_ae.eventually (volume.ae_ne (0:I))] with y hy
  exact lt_of_le_of_ne (y i).2.1 (Ne.symm hy)

private lemma botL {x y : I} (hx : 0 < x) :
    bit ((bottom f).L x y) = L f x y := by
  have h : (bottom f).L x y = true ↔ (x,y) ∈ leftLow f := by
    simp only [bottom, allOn, leftLow, hx, mem_ofPred_eq, true_and, mem_Ioi,decide_eq_true_eq]
  unfold bit L ind
  by_cases e : (x,y) ∈ leftLow f
  · rw [ite_eq_left (h.mpr e),indicator_of_mem e]; rfl
  · rw [ite_eq_right (mt h.mp e),indicator_of_notMem e]

private lemma botR {x y : I} (hy : 0 < y) :
    bit ((bottom f).R x y) = R f y x :=
  botL (f := flipOuter f) hy

private lemma botC (ha : Alternating f) {x y : I} (hx : 0 < x) (hy : 0 < y) :
    bit ((bottom f).C x y) = B f x y := by
  have h : (∃ i : I, 0 < i ∧ f (x,i,y) = true) ↔ 0 < threshold f (x,y) := by
    refine ⟨fun ⟨_,hi,h⟩ => threshold_pos ha hi h, fun h => ?_⟩
    obtain ⟨i,hi,hi'⟩ := exists_between h
    exact ⟨i,hi,bit_of_lt ha hi'⟩
  simp [bottom,someOn,bit,B,ind,indicator,centerLow,h,hx.ne',hy.ne']

private lemma bot_and (a b : Bool) : bit (a && b) = bit a * bit b := by
  cases a <;> cases b <;> norm_num [bit]

private lemma exterior_zero (hr : ∀ᵐ p : T, f p = true ↔ incident f p < τ) (hu : τ ≤ 1) :
    ∀ᵐ p : T, (bottom f).L p.1 p.2.1 = true → f p ≠ true := by
  filter_upwards [hr] with p hp
  intro hl h
  have hs : Ioi (0:I) ⊆ {x | prior f p x = true} := by
    simp only [bottom,allOn,decide_eq_true_eq] at hl
    exact fun x hx => hl x hx
  have h' := measureReal_mono (μ := volume) hs
  rw [measureReal_def volume (Ioi (0:I)),unitInterval.volume_Ioi] at h'
  have he : 1 ≤ (mass (prior f p) : ℝ) := by simpa [mass] using h'
  have hi := hp.mp h
  unfold incident at hi
  linarith [(mass (after f p)).2.1]

private lemma exterior_sum (hr : ∀ᵐ p : T, f p = true ↔ incident f p < τ) (hu : τ ≤ 1) :
    val (fun y => (bottom f).L (y 0) (y 1) && f (vec y)) = 0 ∧
    val (fun y => f (vec y) && (bottom f).R (y 1) (y 2)) = 0 := by
  constructor
  · apply integral_eq_zero_of_ae
    filter_upwards [triple_pres.quasiMeasurePreserving.tendsto_ae.eventually
      (exterior_zero hr hu)] with y hy
    change (bottom f).L (y 0) (y 1) = true → f (vec y) ≠ true at hy
    simp [bit]
    grind
  · apply integral_eq_zero_of_ae
    filter_upwards [(reverse_outer.comp triple_pres).quasiMeasurePreserving.tendsto_ae.eventually
      (exterior_zero (flipOuter_response hr) hu)] with y hy
    change (bottom f).R (y 1) (y 2) = true → f (vec y) ≠ true at hy
    simp [bit]
    grind

private lemma bot_means (hf : Measurable f) (ha : Alternating f) :
    val (fun y => (bottom f).L (y 1) (y 2)) = ∫ y, wL f y ∧
    val (fun y => (bottom f).C (y 1) (y 2)) = ∫ x, ∫ y, B f x y ∧
    val (fun y => (bottom f).R (y 1) (y 2)) = ∫ x, wR f x := by
  have hm : MeasurePreserving (fun y : Y => (y 0,y 2,y 1)) volume volume :=
    ((MeasurePreserving.id volume).prod Measure.measurePreserving_swap).comp triple_pres
  have hl : Measurable (Function.uncurry (L f)) :=
    measurable_const.indicator (leftLow_meas hf ha)
  have hc : Measurable (Function.uncurry (B f)) :=
    measurable_const.indicator (centerLow_meas hf)
  have hr : Measurable (Function.uncurry (R f)) :=
    measurable_const.indicator (rightLow_meas hf ha)
  refine ⟨?_,?_,?_⟩
  · rw [bridge triple_pres (v := fun p => L f p.2.1 p.2.2)
      (hl.comp measurable_snd) (fun _ => ind_bounds _ _) ?_]
    · simp [wL]
    filter_upwards [ae_pos 1] with y hy
    exact botL hy
  · rw [bridge triple_pres (v := fun p => B f p.2.1 p.2.2)
      (hc.comp measurable_snd) (fun _ => ind_bounds _ _) ?_]
    · simp
    filter_upwards [ae_pos 1,ae_pos 2] with y hy hz
    exact botC ha hy hz
  · rw [bridge hm (v := fun p => R f p.2.1 p.2.2)
      (hr.comp measurable_snd) (fun _ => ind_bounds _ _) ?_]
    · simp [wR]
    filter_upwards [ae_pos 2] with y hy
    exact botR hy

private lemma mul_box {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    a * b ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg ha.1 hb.1,(mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩

private lemma bot_pairs (hf : Measurable f) (ha : Alternating f) :
    val (fun y => (bottom f).C (y 0) (y 1) && (bottom f).L (y 1) (y 2)) =
      (∫ x, ∫ y, B f x y * wL f y) ∧
    val (fun y => (bottom f).R (y 0) (y 1) && (bottom f).C (y 1) (y 2)) =
      ∫ x, ∫ y, B f x y * wR f x := by
  have hm : MeasurePreserving (fun y : Y => (y 1,y 2,y 0)) volume volume :=
    (volume_preserving_prodAssoc.comp Measure.measurePreserving_swap).comp triple_pres
  have hl : Measurable (Function.uncurry (L f)) :=
    measurable_const.indicator (leftLow_meas hf ha)
  have hc : Measurable (Function.uncurry (B f)) :=
    measurable_const.indicator (centerLow_meas hf)
  have hr : Measurable (Function.uncurry (R f)) :=
    measurable_const.indicator (rightLow_meas hf ha)
  have hh : Measurable (fun p : T => B f p.1 p.2.1) :=
    hc.comp (measurable_fst.prodMk measurable_snd.fst)
  constructor
  · rw [bridge triple_pres (v := fun p => B f p.1 p.2.1 * L f p.2.1 p.2.2)
      (hh.mul (hl.comp measurable_snd)) (fun _ => mul_box (ind_bounds _ _) (ind_bounds _ _)) ?_]
    · simp [integral_const_mul,wL]
    filter_upwards [ae_pos 0,ae_pos 1] with y hx hy
    rw [bot_and,botC ha hx hy,botL hy]
  · rw [bridge hm (v := fun p => B f p.1 p.2.1 * R f p.1 p.2.2)
      (hh.mul (hr.comp (measurable_fst.prodMk measurable_snd.snd)))
      (fun _ => mul_box (ind_bounds _ _) (ind_bounds _ _)) ?_]
    · simp [integral_const_mul,wR]
    filter_upwards [ae_pos 1,ae_pos 2] with y hy hz
    rw [bot_and,botC ha hy hz,botR hy,mul_comm]

/-- The bottom endpoint identity also applies at price one for optimizers
with a strict response on ones. -/
theorem bottom_best (hf : Measurable f) (ha : Alternating f)
    (hr : ∀ᵐ p : T, f p = true ↔ incident f p < τ) (hu : τ ≤ 1) (hb : Best τ (event f)) :
    τ*((∫ y, wL f y) + (∫ x, ∫ y, B f x y) + ∫ x, wR f x) -
      ((∫ x, ∫ y, B f x y * wL f y) + ∫ x, ∫ y, B f x y * wR f x) =
    3*τ*M (event f) - 4*J (event f) := by
  obtain ⟨hl,hm,hr'⟩ := bot_means hf ha
  obtain ⟨hp,hq⟩ := bot_pairs hf ha
  obtain ⟨hs,ht'⟩ := exterior_sum hr hu
  rw [← hl,← hm,← hr',← hp,← hq]
  conv_lhs =>
    rhs
    lhs
    rw [← zero_add (val _),← hs]
  conv_lhs =>
    rhs
    rw [← add_zero (_ + _),← ht']
  exact (hb.endpoints hf ha).1

theorem bottom_contact (hf : Measurable f) (ha : Alternating f)
    (ht : 0 < τ) (hu : τ < 1)
    (hc : Sharp.Contact gamma τ (M (event f)) (J (event f))) :
    τ*((∫ y, wL f y) + (∫ x, ∫ y, B f x y) + ∫ x, wR f x) -
      ((∫ x, ∫ y, B f x y * wL f y) + ∫ x, ∫ y, B f x y * wR f x) = τ := by
  have hb : Best τ (event f) := by
    intro g hg
    linarith only [hc.1, universal_support hg τ ht]
  have hr := (contact_response hf ht hc).2.2.mono fun _ h => h.2
  exact (bottom_best hf ha hr hu.le hb).trans (hc.moments ht).2.2

end Colouring.Continuum
#print axioms Colouring.Continuum.bottom_contact
#print axioms Colouring.Continuum.bottom_best
