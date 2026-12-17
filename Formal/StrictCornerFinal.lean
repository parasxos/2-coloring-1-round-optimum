module

public import StrictCornerLocal

@[expose] public section


/-! W09. Continuity from above of both residual upper traces at the common initial endpoint. -/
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

include a b c
theorem stem_reverse (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    ∀ x:I,lowerCut (flipOuter (residual g l))<x →
      ∃ y:I,r<y ∧ upperTrace (flipOuter (residual g l)) y<x := by
  intro x hx
  by_contra! hfalse
  have d := regime a b c
  obtain ⟨δ,hd,hu⟩ := width_range a b c d hr hx hfalse
  obtain ⟨w,hw,ht⟩ := c.blocks.blocks.last
  have hw' : σ l<w := by
    change 1-(l:ℝ)<(w:ℝ)
    linarith only [hw,show 0<bCut f from a.active.bpos]
  let ν := Hessian.uniform (initial g l)
  have hn : Hessian.Law (initial g l) ν :=
    Hessian.uniform_law (H_meas ..) (by rw [H_mass d.phase.pos.le d.phase.size];exact d.phase.pos) subset_rfl
  let θ := Hessian.uniform (E₁ l w)
  have hm : Hessian.Law (E₁ l w) θ := Hessian.interval_law hw' subset_rfl
  let C := -Hessian.pair h (ν-θ) (ν-θ)
  have hc : 0≤C := neg_nonneg.mpr (pair_nonpos c.blocks.meas c.blocks.opt (hn.bd.sub hm.bd))
  let W₀ := j₀ g l * δ
  have hp : 0<W₀ := mul_pos (j_pos c) hd
  let ε := W₀^2/(2*height g l*C+1)
  have he : 0<ε := div_pos (pow_pos hp _) (by have := c.pos;positivity)
  have hρ := Hessian.uniform_law (sideRange_meas a.flat.meas ..) (hu ε he) subset_rfl
  have h₀ : W₀≤Hessian.avg (Hessian.uniform (sideRange g l δ ε)) (lowCharge g l) := by
    apply hρ.le_avg (lowCharge_bd a.flat.meas _).int
    filter_upwards with z hz
    exact (mul_le_mul_of_nonneg_left hz.2.1 (j_pos c).le).trans (le_add_of_nonneg_right
      (mul_nonneg (i_pos c).le hz.2.2.1))
  have hs : ∀ x∈sideRange g l δ ε,∀ y∈sideRange g l δ ε,toll g l x y≤2*height g l*ε := by
    intro x hx y hy
    rw [toll,mul_assoc,two_mul]
    exact add_le_add (mul_le_mul hx.1.2.1.le hy.2.2.2 hy.2.2.1 c.pos.le)
      (mul_le_mul hy.1.2.1.le hx.2.2.2 hx.2.2.1 c.pos.le)
  have hu' : W₀^2≤2*height g l*ε*C :=
    (pow_le_pow_left₀ hp.le h₀ 2).trans (narrow_discriminant a b c d hw' ht hρ
      (fun z hz => hz.1) hn hm hs)
  have hi : ε*(2*height g l*C+1)=W₀^2 :=
    div_mul_cancel₀ _ (by have := c.pos;positivity)
  linarith only [hi,hu',he]

#print axioms stem_forward
#print axioms stem_reverse


end Colouring.Continuum.Residual.Arms
