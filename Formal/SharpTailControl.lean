module

public import SharpMiddleProduct
public import SharpOrdered
public import TreeCharge

@[expose] public section


/-!
C13. At the final p ranks, the inverse profile contains the full
middle interval, so the signed payoff there is nonpositive.
-/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

variable {f : Rule} {s : I} {τ : ℝ}

def opposing (s : I) (f : Rule) (x : I) :=
  tailWidth f x * tailWidth (flipOuter f) (reflectAbove s x)

theorem tail_product_bound (ha : Alternating f) (hs : 0 < s)
    (ht : s ≤ lowerCut (flipOuter f))
    (hk : (lowerCut f:ℝ) + (lowerCut (flipOuter f):ℝ) < 1)
    (hr : ∀ᵐ y : I, y < lowerCut f →
      upperTrace f y ≤ reflectAbove s (lowerCut (flipOuter f))) :
    let a := reflectAbove s (lowerCut (flipOuter f))
    let K := 1 - (lowerCut f:ℝ) - (lowerCut (flipOuter f):ℝ) + (s:ℝ)
    let h := (lowerCut (flipOuter f):ℝ) - (s:ℝ)
    let p := middleMin s f
    (∫ x in Ioo a 1, opposing s f x) - (∫ x in Ioo a 1, inverseCost s f x) ≤ K*p*(h-p) := by
  let q := lowerCut f
  let t := lowerCut (flipOuter f)
  let a := reflectAbove s t
  let K := 1 - (q:ℝ) - (t:ℝ) + (s:ℝ)
  let h := (t:ℝ) - s
  let p := middleMin s f
  have ha' : (a:ℝ) = 1+(s:ℝ)-t := reflectAbove_val ht
  have he : K = (a:ℝ) - q := by unfold K; rw [ha']; ring
  have hK : 0 ≤ K := by
    unfold K q t
    linarith only [hk,s.2.1]
  have hp : 0 ≤ p := le_min (sub_nonneg.mpr ht) (tailWidth_box _ _).1
  have hph : p ≤ h := min_le_left _ _
  have hpw : p ≤ tailWidth f a := min_le_right _ _
  let b : I := ⟨1-p,by linarith [(tailWidth_box f a).2],sub_le_self _ hp⟩
  have hb : (b:ℝ) = 1-p := rfl
  have hab : a ≤ b := by
    change (a:ℝ) ≤ 1 - p
    unfold h at hph
    linarith
  have h₀ (x : I) (hx : a < x) : (q:ℝ) ≤ inverseTrace f x := by
    have hh : Iio q ≤ᵐ[volume] {y | upperTrace f y ≤ x} := by
      filter_upwards [hr] with y hy
      exact fun h => (hy h).trans hx.le
    have h' := ENNReal.toReal_mono (measure_ne_top volume _) (measure_mono_ae hh)
    rw [unitInterval.volume_Iio,ENNReal.toReal_ofReal q.2.1] at h'
    exact h'
  have local_bound (x : I) (hx : x ∈ Ioo a 1) :
      opposing s f x - inverseCost s f x ≤ (Ioo a b).indicator (fun _ => K*p) x := by
    have hlow : 0 < reflectAbove s x := hs.trans_le (reflectAbove_ge _ _)
    have ht' : (t:ℝ) ≤ upperTrace (flipOuter f) (reflectAbove s x) :=
      lowerCut_le_upperTrace _ hlow
    have hν : tailWidth (flipOuter f) (reflectAbove s x) ≤ 1 - (t:ℝ) :=
      sub_le_sub_left ht' _
    have hn := (tailWidth_box f x).1
    have hm := le_max_left (inverseTrace f x - (s:ℝ)) 0
    rw [opposing,inverseCost,← mul_sub]
    rcases lt_or_ge x b with hxb|hxb
    · rw [indicator_of_mem (show x ∈ Ioo a b from ⟨hx.1,hxb⟩),mul_comm K]
      have hp' : tailWidth f x ≤ p := by
        have h1 := tailWidth_anti ha hx.1.le
        have h2 : (a:ℝ) < b := hx.1.trans hxb
        have h3 : p < h := by unfold h; linarith only [h2,ha',hb]
        have h4 : p = min h (tailWidth f a) := rfl
        exact h1.trans_eq (min_eq_right (le_of_not_gt fun h' =>
          h3.ne (h4.trans (min_eq_left h'.le)))).symm
      have h' : (q:ℝ) ≤ inverseTrace f x := h₀ _ hx.1
      exact (mul_le_mul_of_nonneg_left (show tailWidth (flipOuter f) (reflectAbove s x) -
        max (inverseTrace f x - (s:ℝ)) 0 ≤ K by linarith only [he,hν,hm,h',ha']) hn).trans
          (mul_le_mul_of_nonneg_right hp' hK)
    · rw [indicator_of_notMem (show x ∉ Ioo a b from fun h' => h'.2.not_ge hxb)]
      have hs' : upperTrace f a ≤ x := by
        change (upperTrace f a:ℝ) ≤ x
        unfold tailWidth at hpw
        linarith only [hpw,hb,show (b:ℝ) ≤ x from hxb]
      have h' := le_inverseTrace ha hs'
      exact mul_nonpos_of_nonneg_of_nonpos hn (by linarith only [hν,hm,h',ha'])
  have ih : Integrable ((Ioo a b).indicator (fun _ => K*p)) volume :=
    (integrable_const _).indicator measurableSet_Ioo
  have ho : Integrable (opposing s f) volume := opposing_int ha s
  have hh := setIntegral_mono_on (ho.sub (inverseCost_int ha s)).integrableOn ih.integrableOn
    (measurableSet_Ioo (a := a) (b := (1:I))) local_bound
  have hsub : Ioo a b ⊆ Ioo a (1:I) := fun _ h' => ⟨h'.1,h'.2.trans_le b.2.2⟩
  simp only [Pi.sub_apply] at hh
  rw [integral_sub ho.integrableOn (inverseCost_int ha s).integrableOn,
    setIntegral_indicator measurableSet_Ioo,inter_eq_self_of_subset_right hsub,
    setIntegral_const,smul_eq_mul,massIoo hab] at hh
  exact hh.trans_eq (show ((b:ℝ)-a)*(K*p) = K*p*(h-p) by
    unfold h
    rw [hb,ha']
    ring)

lemma split_interval {F : I → ℝ} (hf : Integrable F volume) {a b c : I}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (∫ x in Ioo a c, F x) = (∫ x in Ioo a b, F x) + ∫ x in Ioo b c, F x := by
  simp_rw [← integral_Ioc_eq_integral_Ioo]
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc hf.integrableOn hf.integrableOn]

lemma reflected_tail (ha : Alternating f) {q : I} (hq : s ≤ q) :
    (∫ x in Ioo s q, opposing s f x) =
      ∫ x in Ioo (reflectAbove s q) 1, opposing s (flipOuter f) x := by
  have hm : Measurable (opposing s (flipOuter f)) :=
    (tailWidth_meas (flipOuter_alt ha)).mul ((tailWidth_meas ha).comp (reflectAbove_meas s))
  have he : reflectAbove s s = 1 := by
    apply Subtype.ext
    rw [reflectAbove_val le_rfl]
    change 1 + (s:ℝ) - s = 1
    ring
  rw [← he,← reflectAbove_integral le_rfl hq hm]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  change opposing s f x = opposing s (flipOuter f) (reflectAbove s x)
  unfold opposing
  rw [reflectAbove_twice hx.1.le,mul_comm]
  rfl

def middleCost (s : I) (f : Rule) :=
  ∫ x in Ioo (lowerCut f) (reflectAbove s (lowerCut (flipOuter f))), inverseCost s f x

lemma middle_with_tail (ha : Alternating f)
    (hk : (lowerCut f:ℝ) + (lowerCut (flipOuter f):ℝ) < 1)
    (ht : s ≤ lowerCut (flipOuter f)) :
    let a := reflectAbove s (lowerCut (flipOuter f))
    middleCost s f + (∫ x in Ioo a 1, inverseCost s f x) ≤ upperLoss s f := by
  let a := reflectAbove s (lowerCut (flipOuter f))
  have hab : lowerCut f ≤ a := by
    change (lowerCut f:ℝ) ≤ reflectAbove s (lowerCut (flipOuter f))
    rw [reflectAbove_val ht]
    linarith only [hk,s.2.1]
  have hi := inverseCost_int ha s
  change (∫ x in Ioo (lowerCut f) a, inverseCost s f x) +
    (∫ x in Ioo a 1, inverseCost s f x) ≤ ∫ x, inverseCost s f x
  rw [← split_interval hi hab (show a ≤ (1:I) from a.2.2)]
  exact setIntegral_le_integral hi (Filter.Eventually.of_forall fun x =>
    mul_nonneg (tailWidth_box _ _).1 (le_max_right _ _))

theorem middle_product (ha : Alternating f) (hq : s ≤ lowerCut f) (ht : s ≤ lowerCut (flipOuter f))
    (hk : (lowerCut f:ℝ) + (lowerCut (flipOuter f):ℝ) < 1) :
    let a := reflectAbove s (lowerCut (flipOuter f))
    let K := 1 - (lowerCut f:ℝ) - (lowerCut (flipOuter f):ℝ) + (s:ℝ)
    (∫ x in Ioo (lowerCut f) a, opposing s f x) ≤ K * middleMean s f * middleMean s (flipOuter f) := by
  let q := lowerCut f
  let t := lowerCut (flipOuter f)
  let a := reflectAbove s t
  let K := 1-(q:ℝ)-t+s
  have he : (a:ℝ)-q = K := by
    unfold K a
    rw [reflectAbove_val ht]
    ring
  have hp : 0 < K := by
    unfold K q t
    linarith only [hk,s.2.1]
  have hab : q ≤ a := (sub_nonneg.mp (he.trans_ge hp.le) : (q:ℝ) ≤ a)
  have huh := middle_product_raw ha hq (reflectAbove_ge s t) hab
  rw [reflectAbove_twice ht,he] at huh
  let M := ∫ x in Ioo q a, tailWidth f x
  let N := ∫ x in Ioo t (reflectAbove s q), tailWidth (flipOuter f) x
  change (∫ x in Ioo q a, opposing s f x) ≤ K * (M/K) *
    (N/(1-(t:ℝ)-q+s))
  rw [show 1-(t:ℝ)-q+s = K by unfold K; ring, mul_div_cancel₀ _ hp.ne',← mul_div_assoc]
  exact (le_div_iff₀ hp).mpr ((mul_comm _ _).trans_le huh)

#print axioms tail_product_bound
#print axioms middle_product
end Colouring.Continuum
