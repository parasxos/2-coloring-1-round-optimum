module

public import SharpCornerBound

@[expose] public section


/-!
Revised direction test, alt-contact §2. Use the exterior price cap
only through the smaller cut. Beyond that cut use the clipped
minimum instead, charging its width error against the full area.
-/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

def commonArea (f : Rule) := ∫ y in Iio (lowerCut (flipOuter f)), width f y

namespace Charge

variable {f : Rule} {s t a : I} {P : ℝ}

private lemma interval_lower (hf : Measurable f) (ha : Alternating f)
    (hs : s ≤ t) (ht : t ≤ lowerCut f)
    (hw : ∀ᵐ y : I, y < lowerCut f → width f y = (upperTrace f y:ℝ) - lowerCut f)
    (hn : ∀ y, 0 ≤ width f y)
    {G : I → ℝ} (hg : Integrable G volume) (hp : 0 ≤ P)
    (h : ∀ᵐ x, x ∈ Ioo (lowerCut f) a → G x ≤ tailWidth f x ∧ G x ≤ P) :
    ((t:ℝ)-s)*(∫ x in Ioo (lowerCut f) a, G x) - P*(∫ y in Iio t, width f y) ≤
      ∫ y in Ioo s t, payment f (lowerCut f) a y := by
  let D := ∫ x in Ioo (lowerCut f) a, G x
  have hi := width_int hf ha
  have h₁ : (∫ y in Ioo s t, width f y) ≤ ∫ y in Iio t, width f y :=
    setIntegral_mono_set hi.integrableOn (Eventually.of_forall hn)
      (Eventually.of_forall fun _ h => h.2)
  have he : (∫ y in Ioo s t, D - P*width f y) ≤
      ∫ y in Ioo s t, payment f (lowerCut f) a y := by
    refine setIntegral_mono_on_ae ((integrable_const D).sub (hi.const_mul P)).integrableOn
      (payment_int ha _ a).integrableOn measurableSet_Ioo ?_
    filter_upwards [hw] with y hy
    intro hy'
    rw [hy (hy'.2.trans_le ht)]
    exact lower ha (lowerCut_le_upperTrace f ((show (0:I) ≤ s from s.2.1).trans_lt hy'.1))
      hg hp h
  rw [integral_sub (integrable_const _) (hi.const_mul _).integrableOn,
    integral_const_mul,setIntegral_const,smul_eq_mul,massIoo hs] at he
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left h₁ hp) _) he

end Charge
open Charge

variable {f : Rule} {s : I} {τ : ℝ}

private lemma common_charge (a : Onset τ f) (hs : (s:ℝ) = 1-τ) {P : ℝ}
    (hp : 0 ≤ P) (hP : ∀ᵐ x, lowerCut f < x → tailWidth f x ≤ P) :
    let q := lowerCut f
    let t := lowerCut (flipOuter f)
    let K := 1-(q:ℝ)-t+s
    let c := (q:ℝ)-s
    let h := (t:ℝ)-s
    let D := (q:ℝ)-t
    let U := middleMean s f
    let p := middleMin s f
    c*K*U - (p*area f + D*(U-p)*K + min (h*(U-p)*K) (P*commonArea f)) ≤
      middleCost s f := by
  intro q t K c h D U p
  let b := reflectAbove s t
  obtain ⟨_,_,hq,ht,hsum,hb,_⟩ := a.cuts
  have sq : s ≤ q := (hs.trans_lt hq).le
  have st : s ≤ t := (hs.trans_lt ht).le
  have he : (b:ℝ) - q = K := by
    unfold b K
    rw [reflectAbove_val st]
    ring
  have hk : 0 < K := by unfold K q t; linarith only [s.2.1,hsum]
  have qb : q ≤ b := (sub_nonneg.mp (he.trans_ge hk.le) : (q:ℝ) ≤ b)
  have he' : (∫ x in Ioo q b, tailWidth f x) = K*U := (mul_div_cancel₀ _ hk.ne').symm
  have hw : ∀ᵐ y : I, y < q → width f y = (upperTrace f y:ℝ)-q := by
    filter_upwards [bottom_inversion a.alt a.pos a.lt hb (a.no_ties.and a.response)] with y hy
    intro hy'
    have h' : 1-(upperTrace f y:ℝ) = wL f y := hy hy'
    unfold width q
    linarith only [h']
  have hp' : 0 ≤ p := le_min (sub_nonneg.mpr st) (tailWidth_box _ _).1
  have h₁ : h*K*U - P*commonArea f ≤ ∫ y in Ioo s t, payment f q b y := by
    rw [mul_assoc,← he']
    exact interval_lower (a := b) a.meas a.alt st a.orient hw a.widths.1
      (tailWidth_int a.alt) hp (hP.mono fun _ hx e => ⟨le_rfl,hx e.1⟩)
  have h₂ {z : I} (hz : z ≤ q) :
      ((q:ℝ)-z)*K*p-p*area f ≤ ∫ y in Ioo z q, payment f q b y := by
    have h' := first_lower (a := b) a.meas a.alt hz hw (integrable_const p) hp'
      (Eventually.of_forall fun _ e =>
        ⟨(min_le_right _ _).trans (tailWidth_anti a.alt e.2.le),le_rfl⟩)
    rw [setIntegral_const,massIoo qb,smul_eq_mul,he] at h'
    rwa [mul_assoc]
  have h₃ : (∫ y in Ioo s q, payment f q b y) ≤ middleCost s f :=
    (le_add_of_nonneg_right (total_nonneg f q b)).trans (Charge.total a.alt sq)
  have heq : c = D+h := by unfold c D h; ring
  apply le_trans _ h₃
  rw [← sub_sub,sub_le_comm]
  apply le_min
  · have hh := h₂ sq
    change c*K*p-p*area f ≤ _ at hh
    rw [heq] at hh ⊢
    linarith only [hh]
  · have hh := h₂ a.orient
    change D*K*p-p*area f ≤ _ at hh
    rw [split_interval (payment_int a.alt q b) st a.orient,heq]
    linarith only [h₁,hh]

theorem Onset.refined_charge (a : Onset τ f) (hs : (s:ℝ) = 1-τ) :
    let q := (lowerCut f:ℝ)
    let t := (lowerCut (flipOuter f):ℝ)
    let d := (s:ℝ)
    let K := 1-q-t+d
    let c := q-d
    let h := t-d
    let D := q-t
    let A := area f
    let B := area (flipOuter f)
    let P := t+B/h
    let Q := q+A/c
    let p := middleMin s f
    let b := middleMin s (flipOuter f)
    let U := middleMean s f
    let V := middleMean s (flipOuter f)
    c*K*U - (p*A + D*(U-p)*K + min (h*(U-p)*K) (P*commonArea f)) ≤ middleCost s f ∧
    h*K*V - (b*B + min (h*(V-b)*K) (Q*B)) ≤ middleCost s (flipOuter f) := by
  intro q t d K c h D A B P Q p b U V
  obtain ⟨_,_,hq,ht,hsum,hb,hb'⟩ := a.cuts
  obtain ⟨hA,hB,_⟩ := a.penalty_bounds
  obtain ⟨hl,hr⟩ := a.outer_caps
  rw [← hs] at hl hr
  have hsum' : (lowerCut (flipOuter f):ℝ)+(lowerCut f:ℝ) < 1 := by rwa [add_comm]
  have hv := middle_bounds (flipOuter_alt a.alt) (s := s) (hs.trans_lt hq).le hsum'
  have hc := sub_pos.mpr (hs.trans_lt hq)
  have hh := sub_pos.mpr (hs.trans_lt ht)
  have hP : 0 ≤ P := add_nonneg (lowerCut (flipOuter f)).2.1 (div_nonneg hB hh.le)
  have hQ : 0 ≤ Q := add_nonneg (lowerCut f).2.1 (div_nonneg hA hc.le)
  refine ⟨common_charge a hs hP hl,?_⟩
  have hm := middle_charge (flipOuter_meas a.meas) (flipOuter_alt a.alt) a.pos a.lt
    (flipOuter_strict (a.no_ties.and a.response)) (fun x y hx hy => hb' y x hy hx)
    hs ht hq hsum' hQ hr
  dsimp only at hm
  have hff : flipOuter (flipOuter f) = f := rfl
  rw [hff,sub_right_comm 1 (lowerCut (flipOuter f):ℝ) (lowerCut f:ℝ)] at hm
  have hk : 0 ≤ K := by unfold K q t d; linarith only [hsum,s.2.1]
  have hbb : 0 ≤ b*B := mul_nonneg hv.1 hB
  have he : min (h*K*(V-b)+b*B) (Q*B) ≤ b*B + min (h*(V-b)*K) (Q*B) := by
    rw [add_min]
    apply le_min
    · exact (min_le_left _ _).trans_eq (by ring)
    exact (min_le_right _ _).trans (le_add_of_nonneg_left hbb)
  exact (sub_le_sub_left he _).trans
    ((le_add_of_nonneg_right (mul_nonneg hk (le_max_right _ _))).trans hm)

end Colouring.Continuum

#print axioms Colouring.Continuum.Onset.refined_charge
