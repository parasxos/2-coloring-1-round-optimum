module

public import StrictAnchorLaw

@[expose] public section


/-! W00. The initial probability law includes all positive crossings in the charge. -/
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

variable (hw:σ l<w) (hu:∀ᵐ i,σ l < i → i<w → p.lo i=σ l ∧ p.hi i=w)

open Hessian (Law pair pair_int pair_ge pair_le pair_symm separable pair_sub_left
  pair_sub_right dir kernel_quad kernel_polar)
variable {S T:Set I} {ρ ν θ:I→ℝ}

include a b c d
lemma extra_initial (hn:Law (initial g l) ν) :
    Hessian.avg ν (extra g l)=0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [initial_narrow a b c d] with x hx
  by_cases h:x∈initial g l
  · have hl : extraL g l x=0 := by
      apply integral_eq_zero_of_ae
      rw [EventuallyEq,ae_restrict_iff' (H_meas ..)]
      filter_upwards [(arm_gaps a b c).2] with z hz h'
      exact max_eq_right (by linarith only [hz h',(hx h).2.1,c.pos])
    have hr : extraR g l x=0 := by
      apply integral_eq_zero_of_ae
      rw [EventuallyEq,ae_restrict_iff' (H_meas ..)]
      filter_upwards [(arm_gaps a b c).1] with z hz h'
      exact max_eq_right (by linarith only [hz h',(hx h).2.2,c.pos])
    simp [extra,hl,hr]
  simp [hn.supp x h]

include hw hu
theorem exact_probability (hr:Law S ρ) (hs:S⊆cradle g l) (hn:Law (initial g l) ν) :
    ∀ᵐ i, i∈E₁ l w →
      -(2*(Hessian.avg ρ (rightCost g l)*Hessian.avg ρ (leftCost g l)+Hessian.avg ρ (extra g l))) ≤
        pair h (ρ-ν) (ρ-ν) ∧
      pair h (ρ-ν) ν = signal g h l ρ ν i +Hessian.avg ρ (extra g l) := by
  have hh := c.blocks.meas
  have hj := initial_narrow a b c d
  have hc := (lowCharge_bd a.flat.meas l).int
  have h₀ : Hessian.avg ν (lowCharge g l)=0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hj] with x hx
    by_cases h:x∈initial g l
    · simp [lowCharge,(hx h).2.1,(hx h).2.2]
    simp [hn.supp x h]
  filter_upwards [exact_kernel a b c d hw hu] with i hi hi'
  obtain ⟨C,hC⟩ := hi hi'
  have hu := (Hessian.kernel_bd hh).comp (show Measurable (fun x:I=>(x,i)) by fun_prop)
  have ht : Bounded (axisKernel g h l i) := hu.sub (lowCharge_bd a.flat.meas l)
  have hx := (extra_bd a.flat.meas l).int
  have h₁ := split_exact hh hr hn (C:=C) ht.int hx (by
    filter_upwards [hC] with v hv hx hy
    exact (hv (hs hx) (initial_cradle d hy)).2 hy)
  have h₂ := split_exact hh hn hn (C:=C) ht.int hx (by
    filter_upwards [hC] with v hv hx hy
    exact (hv (initial_cradle d hx) (initial_cradle d hy)).2 hy)
  have h₃ := split_ge hh a.flat.meas hr (C:=C) (l:=l) ht (by
    filter_upwards [hC] with v hv hx hy
    exact (hv (hs hx) (hs hy)).1)
  have ht' (φ:I→ℝ) (hφ:Bounded φ) : Hessian.avg φ (axisKernel g h l i) =
      anchored h φ i-Hessian.avg φ (lowCharge g l) := Hessian.avg_sub hφ hu.int hc
  erw [pair_sub_left hh hr.bd hn.bd (hr.bd.sub hn.bd),pair_sub_right hh hr.bd hr.bd hn.bd,
    pair_sub_right hh hn.bd hr.bd hn.bd,pair_sub_left hh hr.bd hn.bd hn.bd,pair_symm h ν ρ,h₁,h₂,
    extra_initial a b c d hn]
  refine ⟨by linarith only [h₃],?_⟩
  rw [ht' ρ hr.bd,ht' ν hn.bd,h₀,signal]
  ring

#print axioms exact_probability


end Colouring.Continuum.Residual.Arms
