module

public import StrictEulerClip

@[expose] public section


/-! R10. Two integrated lower bounds on the signed charges at the first unvisited layer. -/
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


include a b c
theorem weight_left {S:ℝ} (hs:S*Large.gap g^2 ≤ bCut f*(Large.gap g-bCut f))
    (hα:height g l+Large.gap g ≤ α g l) {R:I→ℝ} (hb:Bounded R) (hr:AntitoneOn R (J g l))
    (hp:∀ᵐ y:I,y∈H g l (β g l) → R y∈Icc 0 (leftCost g l y)) :
    i₀ g l*β g l*avg g l R-U₀ g l S*E g l ≤ paidL g l := by
  obtain ⟨T,ht,h₁,h₂⟩ := clipped a b c hs hα hb hr hp
  let V := fun y => α g l-nA g l y
  let P := fun y => (nA g l y-height g l)*leftCost g l y
  have hv : Integrable V volume := ((Bounded.const _).sub (nA_bd a.flat.meas l)).int
  have hi : Integrable P volume := (((nA_bd a.flat.meas l).sub (Bounded.const _)).mul
    (left_bd a.flat.meas l)).int
  have he : (∫ y in leftSet g l, i₀ g l*T y-U₀ g l S*V y) ≤ ∫ y in leftSet g l,P y := by
    refine setIntegral_mono_on_ae (((ht.const_mul _).sub (hv.const_mul _)).integrableOn)
      hi.integrableOn (H_meas _ _ _) ?_
    filter_upwards [left_arm a b c,h₁] with y hy hh hx
    dsimp only [V,P,i₀]
    linarith only [mul_le_mul_of_nonneg_left (hh hx).1 (sub_nonneg.mpr (hy hx).1.le),
      mul_le_mul_of_nonneg_left (hh hx).2 (sub_nonneg.mpr (nA_le a hx.1))]
  rw [integral_sub (ht.const_mul _).integrableOn (hv.const_mul _).integrableOn,
    integral_const_mul,integral_const_mul,show (∫ y in leftSet g l,V y)=E g l from slack a c] at he
  rw [mul_assoc]
  exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_left h₂ (i_pos c).le) le_rfl) he

#print axioms weight_left

abbrev ε (g:Rule) (l:I) :=
  max (Large.gap g*K₀ g l-height g l*j₀ g l) 0/(β g l-height g l)

omit a b c in
lemma refund {K b m z R C:ℝ} (hb:0<b) (hm:0≤ m) (hu:m≤b) (hz:z≤b)
    (hr:R∈Icc (0:ℝ) K) (he:m*R≤ m*K-C) :
    -(max (z*K-C) 0/b)*(b-m) ≤ (m-z)*R := by
  rcases le_total z m with h|h
  · have hn := mul_nonneg (div_nonneg (le_max_right (z*K-C) 0) hb.le) (sub_nonneg.mpr hu)
    linarith only [hn,mul_nonneg (sub_nonneg.mpr h) hr.1]
  have hc : z*R≤ max (z*K-C) 0 :=
    le_trans (by linarith only [he,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hr.2)]) (le_max_left _ _)
  rw [neg_mul,neg_le,div_mul_eq_mul_div,le_div_iff₀ hb]
  linarith only [mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hu),
    mul_nonneg (mul_nonneg hm hr.1) (sub_nonneg.mpr hz)]

include a b c
theorem weight_right : -ε g l*E g l ≤ paidR g l := by
  let V := fun x => β g l-M g l x
  let P := fun x => (M g l x-height g l-Large.gap g)*rightCost g l x
  have hv : Integrable V volume := ((Bounded.const _).sub (M_bd a.flat.meas l)).int
  have hi : Integrable P volume := ((((M_bd a.flat.meas l).sub (Bounded.const _)).sub
    (Bounded.const _)).mul (right_bd a.flat.meas l)).int
  rw [← right_slack a c,← integral_const_mul]
  refine setIntegral_mono_on_ae (hv.const_mul _).integrableOn hi.integrableOn (H_meas _ _ _) ?_
  filter_upwards [right_arm a b c,right_range a b c,right_pair_cost a b c] with x hx hr he hy
  have h₀ : 0<β g l-height g l := by linarith only [d_pos a c,c.right]
  have h₁ : β g l-M g l x=β g l-height g l-(M g l x-height g l) := by ring
  rw [h₁]
  refine refund (z:=Large.gap g) (C:=height g l*j₀ g l) h₀ (sub_nonneg.mpr (hx hy).1.le) (sub_le_sub (M_le a hy.1) le_rfl)
    (by linarith only [c.right]) (hr hy) ?_
  rw [rightCost,K₀,Euler.rawK,α,height_id,j₀]
  linarith only [he hy.1]

#print axioms weight_right


end Colouring.Continuum.Residual.Arms
