module

public import StrictAnchorPair
public import StrictCornerCap

@[expose] public section


/-! W00. Bound both surplus integrals by their linear and quadratic chords. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)

open Hessian (W W_false W_true K F₂ Z kernel)
open ResetData
variable (d:Regime g h l)

lemma chord_terms {x y m K:ℝ} (hm:0 < m) (hk:m<K) (hx:0≤x) (hx':x≤K)
    (hy:0≤y) (hy':y≤K-m) :
    max (x+y-K) 0 ≤ y*x/K ∧ max (x+y-K) 0 ≤ y*x^2/(4*m*(K-m)) := by
  have hp := hm.trans hk
  have hs := sub_pos.mpr hk
  have hw := mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy')
  constructor
  · rw [le_div_iff₀ hp]
    rcases le_total (x+y-K) 0 with h|h
    · rw [max_eq_right h,zero_mul];exact mul_nonneg hy hx
    rw [max_eq_left h]
    linarith only [hw,mul_nonneg (sub_nonneg.mpr hx') hm.le]
  rw [le_div_iff₀ (by positivity)]
  rcases le_total (x+y-K) 0 with h|h
  · rw [max_eq_right h,zero_mul];exact mul_nonneg hy (sq_nonneg _)
  rw [max_eq_left h]
  linarith only [mul_nonneg hm.le hw,mul_nonneg hy (sq_nonneg (x-2*m))]

lemma chord_integrals {S:Set I} {x m K:ℝ} {Y:I→ℝ} (hs:MeasurableSet S)
    (hm:0 < m) (hk:m<K) (hx:0≤x) (hx':x≤K)
    (hi:Integrable Y volume) (hy:∀ᵐ y:I,y∈S→Y y∈Icc 0 (K-m)) :
    let b:=∫ y in S,Y y
    let J:=∫ y in S,max (x+Y y-K) 0
    J≤b*x/K ∧ J≤b*x^2/(4*m*(K-m)) := by
  intro b J
  have hb : IntegrableOn (fun y=>max (x+Y y-K) 0) S volume :=
    ((((integrable_const _).add hi).sub (integrable_const _)).sup (integrable_const _)).integrableOn
  have h₀ (c C:ℝ) (hw:∀ᵐ y:I,y∈S→max (x+Y y-K) 0≤Y y*c/C) : J≤b*c/C := by
    unfold b
    rw [←integral_mul_const,←integral_div]
    exact setIntegral_mono_on_ae hb ((hi.mul_const _).div_const _).integrableOn hs hw
  constructor
  · apply h₀
    filter_upwards [hy] with y h h'
    exact (chord_terms hm hk hx hx' (h h').1 (h h').2).1
  apply h₀
  filter_upwards [hy] with y h h'
  exact (chord_terms hm hk hx hx' (h h').1 (h h').2).2

#print axioms chord_integrals

include a b c
theorem extra_terms {m:ℝ} (hm:0 < m) (hk:m<K₀ g l)
    (hl:m≤height g l)
    (hr:m≤height g l*(β g l-height g l-Large.gap g)/(β g l-height g l)) :
    ∀ᵐ x:I,x∈cradle g l →
      extra g l x≤A₀ g l*rightCost g l x/K₀ g l + B₀ g l*leftCost g l x/K₀ g l ∧
      extra g l x≤(A₀ g l*rightCost g l x^2+B₀ g l*leftCost g l x^2)/(4*m*(K₀ g l-m)) := by
  have ha : ∀ᵐ z:I,z∈leftSet g l → leftCost g l z∈Icc 0 (K₀ g l-m) := by
    filter_upwards [left_range a b c,(arm_gaps a b c).2] with z hz ht h
    exact ⟨(hz h).1,(ht h).trans (sub_le_sub_left hl _)⟩
  have hb : ∀ᵐ z:I,z∈rightSet g l → rightCost g l z∈Icc 0 (K₀ g l-m) := by
    filter_upwards [right_range a b c,arm_gap_exact a b c] with z hz ht h
    exact ⟨(hz h).1,(ht h).trans (sub_le_sub_left hr _)⟩
  filter_upwards [left_range a b c,right_range a b c] with x hx hy h
  obtain ⟨h₁,h₂⟩ := chord_integrals (H_meas ..) hm hk (hx h.2).1 (hx h.2).2
    (right_bd a.flat.meas _).int hb
  obtain ⟨h₃,h₄⟩ := chord_integrals (H_meas ..) hm hk (hy h.1).1 (hy h.1).2
    (left_bd a.flat.meas _).int ha
  unfold extra extraR
  simp_rw [add_comm (rightCost _ _ _) (leftCost _ _ x)]
  rw [add_div]
  exact ⟨add_le_add h₃ h₁,add_le_add h₄ h₂⟩

#print axioms extra_terms


end Colouring.Continuum.Residual.Arms
