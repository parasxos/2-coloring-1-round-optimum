module

public import StrictEulerOrdered

@[expose] public section


/-! R10. One-sided edge limits and vanishing integral defects for both ordered comparisons. -/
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


lemma residual_limit {S : Set I} {V : ℕ → I → ℝ} {w : I → ℝ}
    (hm : ∀ n, Measurable (V n)) (hb : ∀ n z, V n z ∈ Icc (0:ℝ) 1)
    (ht : ∀ z, ∀ᶠ n in atTop, V n z=1-w z) :
    Tendsto (fun n => ∫ z in S, 1-V n z) atTop (𝓝 (∫ z in S, w z)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · exact fun n => (measurable_const.sub (hm n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hb n z).2)]
    exact sub_le_self _ (hb n z).1
  filter_upwards with z
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [ht z] with n hn
  rw [hn,sub_sub_cancel]

variable {v : ℕ → I} (hv : ∀ n, v n<σ l) (ht : Tendsto v atTop (𝓝 (σ l)))
include hv ht
lemma before_limit (hg : Measurable g) (ha : Alternating g) (y : I) :
    Tendsto (fun n => outMiss g l (v n) y) atTop
      (𝓝 (row (lowerCut g) (σ l) (incomingTrace g l) y)) :=
  residual_limit (V:=fun n z => bits g (v n,y,z)) (w:=fun z => incomingTrace g l (y,z))
    (fun _ => (bits_meas hg).comp (by fun_prop)) (fun _ _ => bits_bounds _ _)
    (fun z => prior_limit ha hv ht y z)

lemma center_limit (hg : Measurable g) (ha : Alternating g) (y : I) :
    Tendsto (fun n => inMiss g l (v n) y) atTop
      (𝓝 (col (lowerCut g) (σ l) (centralTrace g l) y)) :=
  residual_limit (V:=fun n z => bits g (z,v n,y)) (w:=fun z => centralTrace g l (z,y))
    (fun _ => (bits_meas hg).comp (by fun_prop)) (fun _ _ => bits_bounds _ _)
    (fun z => middle_limit ha hv ht z y)

omit hv ht in
lemma error_limit {F G : ℕ → I → ℝ} {H:Set I} (hh:MeasurableSet H)
    {r R:ℝ} (hm:∀ n,Measurable (F n)) (hf:∀ n x,0≤F n x)
    (hb:∀ n,∀ᵐ z:I, z∈H → 1-r-G n z ≤ F n z)
    (hg:∀ z:I,z∈H → ∃ p≤R,Tendsto (fun n => G n z) atTop (𝓝 p)) :
    Tendsto (fun n => ∫ z in H,max (1-r-R-F n z) 0) atTop (𝓝 0) := by
  have he : (0:ℝ)=∫ _ in H,(0:ℝ) := by simp
  conv => arg 3;rw [he]
  apply tendsto_integral_of_dominated_convergence (fun _ => |1-r-R|)
  · exact fun n => ((measurable_const.sub (hm n)).max measurable_const).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le ((sub_le_self _ (hf n z)).trans (le_abs_self _)) (abs_nonneg _)
  rw [ae_restrict_iff' hh]
  filter_upwards [ae_all_iff.mpr hb] with z hz hx
  obtain ⟨p,hp,ht⟩ := hg z hx
  have he := (ht.sub_const R).max (tendsto_const_nhds (x:=(0:ℝ)))
  rw [max_eq_right (sub_nonpos.mpr hp)] at he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun _ => le_max_right _ _) (fun n => max_le_max (by linarith only [hz n hx]) le_rfl)

#print axioms error_limit


end Colouring.Continuum.Residual.Arms
