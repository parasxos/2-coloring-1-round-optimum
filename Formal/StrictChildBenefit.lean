module

public import StrictChildLift
public import StrictChildRows
public import StrictChildTriangle

@[expose] public section


/-!
E05. Original-rank lower bound on the benefit in the ordered trial
at an arbitrary low exterior rank. No regularity of that rank beyond
its position relative to the high cube is required.
-/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Child
open Colouring.Tree (expand expand_norm expand_meas affine)

variable {f : Rule} {q x : I} {k : ℝ}

lemma rank_meas (hq : q < 1) : Measurable (rank hq) :=
  (expand_meas hq).comp unitInterval.measurable_symm

lemma rank_end (hq : q < 1) : rank hq 1 = q := by
  apply Subtype.ext
  rw [rank_val,show ((1:I):ℝ) = 1 from rfl]; ring

lemma rank_integral (hq : q < 1) {F : I → ℝ} (hF : Measurable F) :
    (∫ y in Ioc q 1, F y) = (1-(q:ℝ)) * ∫ z, F (rank hq z) := by
  have he : (∫ y in Ioc q 1, F y) = ∫ y in Ioc q 1, F (expand hq (Tree.norm q 1 y)) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    exact congrArg F (expand_norm hq hy).symm
  have h := (affine hq).pres
  have hv := hF.comp (expand_meas hq)
  rw [he]
  change (∫ y in (affine hq).S, (F ∘ expand hq) ((affine hq).e y)) = _
  rw [← integral_map h.aemeasurable hv.aestronglyMeasurable,h.map_eq,integral_smul_measure,
    ENNReal.toReal_ofReal (affine hq).hw,smul_eq_mul]
  have hs : (∫ z, F (rank hq z)) = ∫ y, F (expand hq y) := by
    change (∫ z, (F ∘ expand hq) (σ z)) = _
    rw [← integral_map unitInterval.measurePreserving_symm.aemeasurable
      hv.aestronglyMeasurable,unitInterval.measurePreserving_symm.map_eq]
    rfl
  rw [hs]
  rfl

def Y (f : Rule) (q x a : I) := ∫ z in Ioc q 1, bits f (z,a,x)
def incomingGain (f : Rule) (q : I) (k : ℝ) (x : I) :=
  ∫ a in Ioc q 1, max (1-(q:ℝ)-k-Y f q x a) 0

lemma Y_meas (hf : Measurable f) (q x : I) : Measurable (Y f q x) :=
  (show Measurable (fun p : I × I => bits f (p.2,p.1,x)) from
    (bits_meas hf).comp (by fun_prop)).stronglyMeasurable.integral_prod_right'.measurable

lemma Y_anti (hf : Measurable f) (ha : Alternating f) (hx : x ≤ q) (a : I) :
    Y f q x a ≤ Y f q q a :=
  integral_mono (bits_int hf a x).integrableOn (bits_int hf a q).integrableOn
    (fun _ => bits_alt ha le_rfl le_rfl hx)

lemma Y_exact (hf : Measurable f) (hq : q < 1) (t : I) :
    Y f q q (rank hq t) = (1-(q:ℝ))*volume.real {z | inward f hq (z,t,1) ≠ true} := by
  rw [Y,rank_integral hq (F:=fun z => bits f (z,rank hq t,q)) ((bits_meas hf).comp (measurable_id.prodMk measurable_const))]
  have m : MeasurableSet {z | inward f hq (z,t,1) ≠ true} :=
    ((event_meas (inward_meas hf hq)).preimage (measurable_id.prodMk measurable_const)).compl
  rw [← integral_indicator_one m]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  change bits f (rank hq z,rank hq t,q) = {u | (!f (rank hq u,rank hq t,rank hq 1)) ≠ true}.indicator
    (1:I → ℝ) z
  rw [rank_end hq]
  simp [bits,indicator,event]
  by_cases he : f (rank hq z,rank hq t,q) = true <;> simp [he]

lemma benefit_scale (hf : Measurable f) (ha : Alternating f) (hq : q < 1)
    (hx : x ≤ q) (k : ℝ) :
    (1-(q:ℝ))^2*(∫ t, benefit (inward f hq) (k/(1-(q:ℝ))) t) ≤ incomingGain f q k x := by
  have hs : 0 < 1-(q:ℝ) := sub_pos.mpr hq
  have m : Measurable (fun a => max (1-(q:ℝ)-k-Y f q x a) 0) :=
    (measurable_const.sub (Y_meas hf q x)).max measurable_const
  have i : Integrable (fun a => max (1-(q:ℝ)-k-Y f q x (rank hq a)) 0) volume := by
    apply Integrable.of_bound (m.comp (rank_meas hq)).aestronglyMeasurable
      (max (1-(q:ℝ)-k) 0)
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le_max (sub_le_self _ (integral_nonneg (fun _ => (bits_bounds _ _).1))) le_rfl
  rw [incomingGain,rank_integral hq m,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hs.le
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ =>
    mul_nonneg hs.le (le_max_right _ _)) i ?_
  filter_upwards with t
  rw [benefit,mul_max_of_nonneg _ _ hs.le,mul_zero,mul_sub,mul_sub,mul_one,mul_div_cancel₀ _ hs.ne',
    ← Y_exact hf hq]
  exact max_le_max (sub_le_sub_left (Y_anti hf ha hx _) _) le_rfl

theorem incoming_bound (hf : Measurable f) (ha : Alternating f)
    (hx : x ≤ q) (hp : 0 < k) (hk : 9/8*k ≤ 1-(q:ℝ)) :
    let c := 1-(q:ℝ)-k
    (c^2-(k/8)^2)/2 - Real.sqrt ((c-k/8)*highLoss f q k/k) ≤ incomingGain f q k x := by
  let s := 1-(q:ℝ)
  have hs : 0 < s := by unfold s; linarith
  have hq : q < 1 := unitInterval.coe_lt_one.mp (sub_pos.mp hs)
  let r : I := ⟨(s-9/8*k)/s,div_nonneg (sub_nonneg.mpr hk) hs.le,
    (div_le_one hs).mpr (by linarith)⟩
  have hr : r < 1 := show (s-9/8*k)/s < 1 from (div_lt_one hs).mpr (by linarith)
  have hl : 9/8*(k/s) ≤ 1-(r:ℝ) := by
    change 9/8*(k/s) ≤ 1-(s-9/8*k)/s
    field_simp
    linarith
  have e := benefit_bound (inward_meas hf hq) (inward_alt ha hq) hr (div_pos hp hs) hl
  have u := (mul_le_mul_of_nonneg_left e (sq_nonneg s)).trans (benefit_scale hf ha hq hx k)
  apply le_trans _ u
  rw [loss_scale hf hq,mul_sub,← Real.sqrt_sq (sq_nonneg s),← Real.sqrt_mul (sq_nonneg _)]
  rw [Real.sqrt_sq (sq_nonneg s)]
  change ((s-k)^2-(k/8)^2)/2 - Real.sqrt ((s-k-k/8)*(s^4*loss (inward f hq) (k/s))/k) ≤
    s^2*((r:ℝ)*(1-k/s)-(r:ℝ)^2/2)-Real.sqrt ((s^2)^2*((r:ℝ)*loss (inward f hq) (k/s)/(k/s)))
  apply le_of_eq
  congr 2
  all_goals unfold r; dsimp only; field_simp; ring

#print axioms incoming_bound
end Colouring.Continuum.Child
