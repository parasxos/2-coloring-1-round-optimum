module

public import TreeCharge

@[expose] public section


/-!
C13. The inverse charge from the first interval admits two lower
bounds. One uses the cap on omitted mass and one uses the lower
bound at the separating endpoint. The middle ranks add a further
nonnegative charge. All three are estimates of actual integrals.
-/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Charge

variable {f : Rule} {s q a : I} {P : ℝ}

lemma first_lower (hf : Measurable f) (ha : Alternating f)
    (hs : s ≤ lowerCut f)
    (hw : ∀ᵐ y : I, y < lowerCut f → width f y = (upperTrace f y:ℝ) - lowerCut f)
    {G : I → ℝ} (hg : Integrable G volume) (hp : 0 ≤ P)
    (h : ∀ᵐ x, x ∈ Ioo (lowerCut f) a → G x ≤ tailWidth f x ∧ G x ≤ P) :
    ((lowerCut f:ℝ)-s)*(∫ x in Ioo (lowerCut f) a, G x) - P*area f ≤
      ∫ y in Ioo s (lowerCut f), payment f (lowerCut f) a y := by
  let q := lowerCut f
  let D := ∫ x in Ioo q a, G x
  have hw' : 0 ≤ᵐ[volume.restrict (Iio q)] width f := by
    rw [EventuallyLE,ae_restrict_iff' measurableSet_Iio]
    filter_upwards [hw,volume.ae_ne (0:I)] with y hy hy'
    intro hyq
    have hu := lowerCut_le_upperTrace f (show (0:I) < y from
      lt_of_le_of_ne (show (0:I) ≤ y from y.2.1) hy'.symm)
    rw [hy hyq]
    exact sub_nonneg.mpr hu
  have hi := width_int hf ha
  have h₁ : (∫ y in Ioo s q, width f y) ≤ area f :=
    setIntegral_mono_set hi.integrableOn hw' (Eventually.of_forall fun _ h => h.2)
  have he : (∫ y in Ioo s q, D - P*width f y) ≤ ∫ y in Ioo s q, payment f q a y := by
    refine setIntegral_mono_on_ae ((integrable_const D).sub (hi.const_mul P)).integrableOn
      (payment_int ha q a).integrableOn measurableSet_Ioo ?_
    filter_upwards [hw] with y hy
    intro hy'
    rw [hy hy'.2]
    exact lower ha (lowerCut_le_upperTrace f ((show (0:I) ≤ s from s.2.1).trans_lt hy'.1))
      hg hp h
  rw [integral_sub (integrable_const _) (hi.const_mul _).integrableOn,
    integral_const_mul,setIntegral_const,smul_eq_mul,massIoo hs] at he
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left h₁ hp) _) he

lemma middle_lower (ha : Alternating f) (hs : lowerCut f ≤ a)
    (hp : 0 ≤ P) (h : ∀ᵐ x : I, lowerCut f < x → tailWidth f x ≤ P) :
    let k := (a:ℝ) - lowerCut f
    let D := ∫ x in Ioo (lowerCut f) a, tailWidth f x
    (k+P)*D - P*k*(1-(lowerCut f:ℝ)) ≤
      ∫ y in Ioo (lowerCut f) a, payment f (lowerCut f) a y := by
  let q := lowerCut f
  let D := ∫ x in Ioo q a, tailWidth f x
  have hh := tailWidth_int ha
  have hw : Integrable (fun y => 1-(q:ℝ)-tailWidth f y) volume :=
    (integrable_const _).sub hh
  have he : (∫ y in Ioo q a, D - P*(1-(q:ℝ)-tailWidth f y)) ≤
      ∫ y in Ioo q a, payment f q a y := by
    refine setIntegral_mono_on ((integrable_const D).sub (hw.const_mul _)).integrableOn
      (payment_int ha q a).integrableOn measurableSet_Ioo ?_
    intro y hy
    have hl := lower (a := a) ha
      (lowerCut_le_upperTrace f ((show (0:I) ≤ q from q.2.1).trans_lt hy.1)) hh hp
      (h.mono fun _ hx e => ⟨le_rfl,hx e.1⟩)
    have h' : 1-(q:ℝ)-tailWidth f y = (upperTrace f y:ℝ)-q := by unfold tailWidth; ring
    rw [h']
    exact hl
  rw [integral_sub (integrable_const D) (hw.const_mul P).integrableOn,integral_const_mul,
    integral_sub (integrable_const (1-(q:ℝ))) hh.integrableOn,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,massIoo hs] at he
  dsimp only [D,q] at he ⊢
  linarith only [he]

end Colouring.Continuum.Charge

namespace Colouring.Continuum

open Charge

theorem middle_charge {f : Rule} {s : I} {τ P : ℝ} (hf : Measurable f) (ha : Alternating f)
    (ht : 0 < τ) (hu : τ < 1)
    (hr : ∀ᵐ p : T, incident f p ≠ τ ∧ (f p = true ↔ incident f p < τ))
    (hb : ∀ x y : I, (x:ℝ) < 1-τ → y < lowerCut f → threshold f (x,y) = 0)
    (hs : (s:ℝ) = 1-τ)
    (hq : 1-τ < (lowerCut f:ℝ)) (ht' : 1-τ < (lowerCut (flipOuter f):ℝ))
    (hsum : (lowerCut f:ℝ)+(lowerCut (flipOuter f):ℝ) < 1)
    (hp : 0 ≤ P) (hP : ∀ᵐ x : I, lowerCut f < x → tailWidth f x ≤ P) :
    let q := lowerCut f
    let t := lowerCut (flipOuter f)
    let k := 1-(q:ℝ)-t+s
    let c := (q:ℝ)-s
    let h := (t:ℝ)-s
    let U := middleMean s f
    let p := middleMin s f
    c*k*U - min (c*k*(U-p)+p*area f) (P*area f) +
      k*max ((k+P)*U-P*(k+h)) 0 ≤
      ∫ x in Ioo q (reflectAbove s t), inverseCost s f x := by
  let q := lowerCut f
  let t := lowerCut (flipOuter f)
  let a := reflectAbove s t
  let k := 1-(q:ℝ)-t+s
  let c := (q:ℝ)-s
  let h := (t:ℝ)-s
  let U := middleMean s f
  let p := middleMin s f
  have sq : s ≤ q := (hs.trans_lt hq).le
  have st : s ≤ t := (hs.trans_lt ht').le
  have he : (a:ℝ) - q = k := by
    unfold a k
    rw [reflectAbove_val st]
    ring
  have hk : 0 < k := by
    change 0 < 1 - (lowerCut f:ℝ) - (lowerCut (flipOuter f):ℝ) + (s:ℝ)
    linarith only [s.2.1,hsum]
  have qa : q ≤ a := (sub_nonneg.mp (he.trans_ge hk.le) : (q:ℝ) ≤ a)
  have he' : (∫ x in Ioo q a, tailWidth f x) = k*U := (mul_div_cancel₀ _ hk.ne').symm
  have hw : ∀ᵐ y : I, y < q → width f y = (upperTrace f y:ℝ)-q := by
    filter_upwards [bottom_inversion ha ht hu hb hr] with y hy
    intro hy'
    have h' : 1-(upperTrace f y:ℝ) = wL f y := hy hy'
    unfold width q
    linarith only [h']
  have hp' : 0 ≤ p := le_min (sub_nonneg.mpr st) (tailWidth_box _ _).1
  have h₁ := first_lower (a := a) hf ha sq hw (tailWidth_int ha) hp
    (hP.mono fun _ hx e => ⟨le_rfl,hx e.1⟩)
  have h₂ := first_lower (a := a) hf ha sq hw (integrable_const p) hp'
    (Eventually.of_forall fun _ e =>
      ⟨(min_le_right _ _).trans (tailWidth_anti ha e.2.le),le_rfl⟩)
  have h₃ := middle_lower ha qa hp hP
  change c * (∫ x in Ioo q a, tailWidth f x) - P*area f ≤
      ∫ y in Ioo s q, payment f q a y at h₁
  rw [he'] at h₁
  rw [setIntegral_const,massIoo qa,smul_eq_mul,he] at h₂
  dsimp only at h₃
  rw [he,he'] at h₃
  have h₄ : c*k*U-min (c*k*(U-p)+p*area f) (P*area f) ≤
      ∫ y in Ioo s q, payment f q a y := by
    rw [sub_le_iff_le_add,add_comm,← sub_le_iff_le_add]
    apply le_min
    · change c*(k*p)-p*area f ≤ ∫ y in Ioo s q, payment f q a y at h₂
      linarith only [h₂]
    · linarith only [h₁]
  have h₅ : k*max ((k+P)*U-P*(k+h)) 0 ≤ ∫ y in Ioo q a, payment f q a y := by
    rw [mul_max_of_nonneg _ _ hk.le,mul_zero]
    have hide : 1-(lowerCut f:ℝ) = k+h := by unfold k h q; ring
    rw [hide] at h₃
    exact max_le (by linarith only [h₃]) (total_nonneg f q a)
  exact (add_le_add h₄ h₅).trans (Charge.total ha sq)

end Colouring.Continuum
#print axioms Colouring.Continuum.middle_charge
