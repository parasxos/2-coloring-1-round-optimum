module

public import StrictAnchorLocal
public import SharpChildDiscriminant

@[expose] public section


/-! W00. Pointwise analysis follows only after averaging, including at ties. -/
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

/-- The nonpositive quadratic condition after combining the initial
law with the remaining part of the top direction. -/
def MixedBound (g:Rule) (l:I) (Q T C:ℝ) : Prop :=
  ∀ ρ:I→ℝ,Law (cradle g l) ρ →
    (Q*Hessian.avg ρ (rightCost g l)+T*Hessian.avg ρ (leftCost g l)-Hessian.avg ρ (extra g l))^2≤
      C*(4*Hessian.avg ρ (rightCost g l)*Hessian.avg ρ (leftCost g l)+4*Hessian.avg ρ (extra g l))

theorem mixed_local (hg:Measurable g) {Q T C:ℝ} (hb:MixedBound g l Q T C) :
    ∀ᵐ x:I,x∈cradle g l →
      (Q*rightCost g l x+T*leftCost g l x-extra g l x)^2 ≤
        C*(4*rightCost g l x*leftCost g l x+4*extra g l x) := by
  let U:= {z:ℝ×ℝ×ℝ|(Q*z.1+T*z.2.1-z.2.2)^2≤C*(4*z.1*z.2.1+4*z.2.2)}
  have hu : IsClosed U := isClosed_le (by fun_prop) (by fun_prop)
  exact law_localize (right_bd hg l) (left_bd hg l) (extra_bd hg l) (cradle_meas ..) hu hb

lemma reduce_mix {Q T C A B K m r v j:ℝ} (hr:0≤r) (hv:0≤v)
    (hx:0<Q-A/K) (hy:0<T-B/K) (hc:0≤C)
    (h₁:j≤A*v/K+B*r/K) (h₂:j≤(A*v^2+B*r^2)/(4*m*(K-m)))
    (hm:(Q*v+T*r-j)^2≤C*(4*v*r+4*j)) :
    ((Q-A/K)*v+(T-B/K)*r)^2 ≤ C*(4*r*v+(A*v^2+B*r^2)/(m*(K-m))) := by
  have he : (Q-A/K)*v+(T-B/K)*r≤Q*v+T*r-j := by
    rw [sub_mul,sub_mul,div_mul_eq_mul_div,div_mul_eq_mul_div]
    linarith only [h₁]
  refine (pow_le_pow_left₀ (add_nonneg (mul_nonneg hx.le hv) (mul_nonneg hy.le hr)) he 2).trans
    (hm.trans (mul_le_mul_of_nonneg_left ?_ hc))
  rw [show 4*v*r=4*r*v by ring]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ)≤4)).trans_eq ?_)
  rw [mul_assoc (4:ℝ) m,←div_div]
  ring

#print axioms mixed_local
#print axioms reduce_mix


end Colouring.Continuum.Residual.Arms
