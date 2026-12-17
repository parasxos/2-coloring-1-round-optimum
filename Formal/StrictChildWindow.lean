module

public import StrictChildBenefit

@[expose] public section


/-! E05. Change all three coordinates of the weighted triangle back
from the normalized child to the original high interval. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Child

variable {f : Rule} {q r : I} {W : I → ℝ}

lemma rank_anti (hq : q < 1) : StrictAnti (rank hq) := by
  intro x y he
  change (rank hq y:ℝ) < rank hq x
  rw [rank_val,rank_val]
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left (show (x:ℝ) < y from he)
    (show 0 < 1-(q:ℝ) from sub_pos.mpr hq)) _

lemma rank_window (hq : q < 1) {F : I → ℝ} (hF : Measurable F) (a b : I) :
    (∫ y in Ioc (rank hq b) (rank hq a), F y) =
      (1-(q:ℝ)) * ∫ z in Ioo a b, F (rank hq z) := by
  have sub : Ioc (rank hq b) (rank hq a) ⊆ Ioc q (1:I) := by
    intro x h
    have e : q ≤ rank hq b := (rank_end hq).symm.trans_le ((rank_anti hq).antitone b.2.2)
    exact ⟨e.trans_lt h.1,x.2.2⟩
  have he := rank_integral hq (hF.indicator (measurableSet_Ioc (a:=rank hq b) (b:=rank hq a)))
  rw [setIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_right sub] at he
  rw [he,← integral_Ico_eq_integral_Ioo,← integral_indicator measurableSet_Ico]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  have m : rank hq z ∈ Ioc (rank hq b) (rank hq a) ↔ z ∈ Ico a b :=
    ((rank_anti hq).lt_iff_gt.and (rank_anti hq).le_iff_ge).trans and_comm
  by_cases k : z ∈ Ico a b
  · rw [indicator_of_mem k,indicator_of_mem (m.mpr k)]
  · rw [indicator_of_notMem k,indicator_of_notMem (mt m.mp k)]

def weighted (f : Rule) (W : I → ℝ) (q y a : I) :=
  ∫ z in Ioc q 1, W z*(1-bits f (z,a,y))

def exterior (f : Rule) (W : I → ℝ) (q r y : I) :=
  ∫ a in Ioc (σ r) y, weighted f W q y a

def highTriangle (f : Rule) (W : I → ℝ) (q r : I) :=
  ∫ y in Ioc (σ r) 1, exterior f W q r y

lemma weighted_meas (hf : Measurable f) (hw : Measurable W) (q : I) :
    Measurable (Function.uncurry (weighted f W q)) :=
  (show Measurable (fun p : (I × I) × I => W p.2*(1-bits f (p.2,p.1.2,p.1.1))) from
    (hw.comp measurable_snd).mul (measurable_const.sub ((bits_meas hf).comp
      (by fun_prop)))).stronglyMeasurable.integral_prod_right'.measurable

lemma exterior_meas (hf : Measurable f) (hw : Measurable W) (q r : I) :
    Measurable (exterior f W q r) := by
  let D := {p : I × I | σ r < p.2 ∧ p.2 ≤ p.1}
  have hd : MeasurableSet D := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le (f:=fun p : I × I => p.2) (g:=fun p => p.1) measurable_snd measurable_fst)
  let F := D.indicator (Function.uncurry (weighted f W q))
  have hm : Measurable F := (weighted_meas hf hw q).indicator hd
  have he : exterior f W q r = fun y => ∫ a, F (y,a) := by
    funext y
    rw [exterior,← integral_indicator measurableSet_Ioc]
    rfl
  rw [he]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

lemma weighted_eq (hf : Measurable f) (hw : Measurable W) (hq : q < 1) (t x : I) :
    weighted f W q (rank hq t) (rank hq x) =
      (1-(q:ℝ))*weight (inward f hq) (W ∘ rank hq) t x := by
  have hm : Measurable (fun z => W z*(1-bits f (z,rank hq x,rank hq t))) :=
    hw.mul (measurable_const.sub ((bits_meas hf).comp (measurable_id.prodMk measurable_const)))
  rw [weighted,rank_integral hq hm]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  change W (rank hq z)*(1-bits f (rank hq z,rank hq x,rank hq t)) =
    W (rank hq z)*bits (inward f hq) (z,x,t)
  have he : inward f hq (z,x,t) = !(f (rank hq z,rank hq x,rank hq t)) := rfl
  cases h : f (rank hq z,rank hq x,rank hq t) <;> simp [bits,event,indicator,he,h]

theorem triangle_scale (hf : Measurable f) (hw : Measurable W)
    (hq : q < 1) {b : I} (hb : rank hq b = σ r) :
    highTriangle f W q r =
      (1-(q:ℝ))^3*(∫ t in Iic b, triangle (inward f hq) (W ∘ rank hq) b t) := by
  have he (t : I) : exterior f W q r (rank hq t) =
      (1-(q:ℝ))^2*triangle (inward f hq) (W ∘ rank hq) b t := by
    have m : Measurable (weighted f W q (rank hq t)) :=
      (weighted_meas hf hw q).comp (measurable_const.prodMk measurable_id)
    rw [exterior,← hb,rank_window hq m]
    simp_rw [weighted_eq hf hw hq,integral_const_mul]
    rw [triangle,pow_two,mul_assoc]
  have z : rank hq 0 = 1 := by apply Subtype.ext; rw [rank_val]; simp
  have m := rank_window hq (exterior_meas hf hw q r) 0 b
  rw [hb,z,← integral_Ico_eq_integral_Ioo,show Ico (0:I) b = Iio b from by
    ext x; exact and_iff_right x.2.1,← integral_Iic_eq_integral_Iio] at m
  rw [highTriangle,m]
  simp_rw [he,integral_const_mul]
  ring

#print axioms triangle_scale
end Colouring.Continuum.Child
