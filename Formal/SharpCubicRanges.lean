module

public import SharpCubicTangent

@[expose] public section


/-! R11. A short list of exact rational substitutions for the
height cutoffs. The spacing inequalities are sharpened as soon as
the prefix contains a sufficient number of blocks. -/
noncomputable section
namespace Colouring.Continuum.Residual.Cubic
variable {N z e κ h H ν d w : ℝ} {n : ℕ}

structure Cutoffs (z h : ℝ) : Prop where
  zmin : 0.080<z
  zmax : z<0.145
  first : z≤0.090 → 0.065<h
  second : z≤0.096 → 0.064<h
  third : z≤0.104 → 0.062<h
  fourth : z≤0.109 → 0.0605<h
  fifth : z≤0.116 → 0.060<h
  sixth : z≤0.123 → 0.05825<h
  seventh : 0.057<h

namespace Inputs
variable (a:Inputs N z e κ h n) (hh:h≤0.068)
include a hh

lemma more : 10≤n := by
  apply a.count (u:=6/7*0.165)
  · linarith only [a.cap,a.coarse_z hh]
  norm_num
  linarith only [a.large_parent hh,a.coarse_z hh,hh]

lemma e₁ : e≤11/14*z := by
  have he := a.e_cap (a.more hh)
  norm_num at he
  linarith only [he]

lemma fine_z : z<0.149 :=
  (a.shell (a.charge (a.e₁ hh) (s:=0.168) (by norm_num)) (by norm_num)
    (show (0:ℝ)≤0.056 by norm_num) (by norm_num) (by norm_num)).resolve_left
      (a.fine_height hh).not_gt

lemma payment : 0.1716*z^2 ≤ e*(z-e) := by
  have hc : 12≤n := by
    apply a.count (u:=11/14*0.149)
    · linarith only [a.e₁ hh,a.fine_z hh]
    norm_num
    linarith only [a.large_parent hh,a.fine_z hh,hh]
  exact a.charge (a.e_cap hc) (by norm_num)

lemma extra (hz:z≤0.096) : 0.176*z^2 ≤ e*(z-e) := by
  have hc : 17≤n := by
    apply a.count (u:=6/7*0.096)
    · linarith only [a.cap,hz]
    norm_num
    linarith only [a.large_parent hh,hz,hh]
  exact a.charge (a.e_cap hc) (by norm_num)

lemma cutoffs : Cutoffs z h := by
  have near {H w : ℝ} := a.fine_step (w:=w) (H:=H) (a.large_parent hh).le (a.coarse_z hh).le
  have last : 0.057<h := by
    refine near (w:=0.149) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (a.fine_z hh).le
    all_goals norm_num [A,corr,P,Cubic.slope,Q₀,base]
  have low : 0.080<z := by
    by_contra! h₁
    refine hh.not_gt (near (w:=0.080) ?_ ?_ ?_ ?_ ?_ ?_ ?_ h₁)
    all_goals norm_num [A,corr,P,Cubic.slope,Q₀,base]
  have high : z<0.145 := (a.shell (a.payment hh) (by norm_num)
    (show (0:ℝ)≤0.057 by norm_num) (by norm_num) (by norm_num)).resolve_left last.not_gt
  refine ⟨low,high,?_,?_,?_,?_,?_,?_,last⟩
  all_goals
    intro hz
    refine near ?_ ?_ ?_ ?_ ?_ ?_ ?_ hz
    all_goals norm_num [A,corr,P,Cubic.slope,Q₀,base]

#print axioms cutoffs
end Inputs
end Colouring.Continuum.Residual.Cubic
