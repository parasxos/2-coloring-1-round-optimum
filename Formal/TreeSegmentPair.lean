module

public import TreeSegmentSeparation

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Lift
open ZPlateau Strip Hessian
open WeightedLayer (Guard Stable plateauRank plateauLength TerminalData)
open Collapse (Bounded bbits)
open Colouring.Tree (weight)


variable {f:Rule} {r x y : I}

lemma mixed_kernel (hy:HighAt f y)
    (hf:Measurable f) (ha:Alternating f) (h:OneAtTies (1-(r:ℝ)) f)
    {L M:I} (hl:lowerCut f≤L) (he:upperCut f=(L:ℝ))
    (ht:∀ᵐ p:I×I,threshold f p=1 ↔ L<p.1 ∧ M<p.2) :
    ∀ᵐ x:I,x<lowerCut f → kernel f r (x,y) =
      2-(∫ z,N f z x)-(∫ z,D f z x)-(1-(M:ℝ))*max ((upperTrace f x:ℝ)-L) 0-
      Hessian.outer f x y-(r:ℝ)*(1+(upperTrace f x:ℝ)) := by
  filter_upwards [hy.sections,hy.zero hf ha,mixed_Z hy hf ha h hl he ht] with x hx hd hn
  intro l
  have h₀ : (x:ℝ) < upperCut f := lt_of_lt_of_eq (show (x:ℝ)<L from l.trans_le hl) he.symm
  have he : N f x y = 1 := by
    rw [← N_integral hf]
    have h₁ : ∀ᵐ z, W f z x y = 1 := (hx.2 l).mono fun _ hz => W_one hz
    rw [integral_congr_ae h₁]
    simp
  have h₁ : Hessian.charge f x y = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [mass_zero_ae (u:=fun z => f (x,y,z)) (hd h₀)] with z hz
    rw [W_zero (show f (x,y,z) ≠ true from by simp [hz]),zero_mul]; rfl
  have h₂ : Hessian.charge (flipOuter f) y x = ∫ z, N f z x := by
    apply integral_congr_ae
    filter_upwards [hx.2 l] with z hz
    change W f z x y * N f z x = _
    rw [W_one hz,one_mul]

  have hc : center f (x,y)=(upperTrace f x:ℝ) := by
    rw [←massIio (upperTrace f x),←integral_indicator_one measurableSet_Iio]
    apply integral_congr_ae
    filter_upwards [hx.1] with z hz
    by_cases h:z<upperTrace f x
    · rw [W_one (hz.mpr h),indicator_of_mem (show z∈Iio (upperTrace f x) from h)]
      rfl
    rw [W_zero (mt hz.mp h),indicator_of_notMem (show z∉Iio (upperTrace f x) from h)]
  rw [kernel_eq hf,F₂,K,hd h₀,he,h₁,h₂,hn l,hc]
  ring

lemma transpose (hf:Measurable f) (r:I) (p:Pair) :
    kernel (flipOuter f) r p=kernel f r p.swap := by
  rw [kernel_eq (flipOuter_meas hf),kernel_eq hf,F_flip]
  change _ - (r:ℝ)*(D f p.2 p.1 + N f p.2 p.1 + center f p.swap) = _
  rw [add_comm (D f _ _)]
  rfl

#print axioms mixed_kernel

end Colouring.Continuum.Residual.Arms.Lift
