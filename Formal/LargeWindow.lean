module

public import LargeIntegral
public import StrictShellDCT

@[expose] public section


/-! A12. Pass to the one-sided limit on increasing domains.
Only convergence from below is needed. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Hessian Strip
open Colouring.Tree (both)
open Collapse (Bounded bbits)
variable {f g h : Rule} {e X s m l i y z : I} {r w x : I}

open scoped Topology
open ShellLimit
variable {v : ℕ → I} {d : I} {A : ℕ → Pair → ℝ} {B : Pair → ℝ}

structure Approach (v : ℕ → I) (w : I) : Prop where
  below : ∀ n, v n < w
  tends : Tendsto v atTop (𝓝 w)

namespace Approach
variable (c : Approach v w)
include c

lemma moving {F : ℕ → I → ℝ} {H : I → ℝ} (b : Conv (Ioo d w) F H) :
    Tendsto (fun n => ∫ x in Ioo d (v n), F n x) atTop (𝓝 (∫ x in Ioo d w, H x)) := by
  let G := fun n => (Iio (v n)).indicator (F n)
  have he (n : ℕ) : (∫ x in Ioo d w, G n x) = ∫ x in Ioo d (v n), F n x := by
    unfold G
    rw [setIntegral_indicator measurableSet_Iio,
      show Ioo d w ∩ Iio (v n) = Ioo d (v n) by
        ext x; exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans (c.below n)⟩,h.2⟩⟩]
  simp_rw [← he]
  suffices hh : Conv (Ioo d w) G H from hh.integral measurableSet_Ioo
  refine ⟨fun n => (b.bd n).indicator measurableSet_Iio,?_,?_⟩
  · obtain ⟨u,hu⟩ := b.ub
    refine ⟨u,fun n x => ?_⟩
    by_cases h : x<v n
    · exact le_of_eq_of_le (congrArg abs (indicator_of_mem (show x ∈ Iio (v n) from h) (F n))) (hu n x)
    simp only [G,indicator_of_notMem (show x∉Iio (v n) from h),abs_zero]
    exact (abs_nonneg _).trans (hu n x)
  filter_upwards [b.lim] with x hx h
  refine (hx h).congr' ?_
  filter_upwards [c.tends.eventually (Ioi_mem_nhds h.2)] with n hn
  exact (indicator_of_mem (show x∈Iio (v n) from hn) (F n)).symm

lemma row_lim (b : Conv (Ioo d w ×ˢ Ioo d w) A B) :
    Conv (Ioo d w) (fun n => row d (v n) (A n)) (row d w B) := by
  obtain ⟨u,hu⟩ := b.ub
  refine ⟨fun n => row_bd (b.bd n) _ _,⟨u,?_⟩,?_⟩
  · intro n x
    rw [row,← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    apply (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (integrable_const u) (Eventually.of_forall fun y =>
        (Real.norm_eq_abs _).trans_le (hu n (x,y)))).trans
    rw [setIntegral_const,smul_eq_mul]
    exact mul_le_of_le_one_left ((abs_nonneg _).trans (hu n (x,x))) measureReal_le_one
  filter_upwards [ae_fwd b.lim] with x hx hs
  have bb : Conv (Ioo d w) (fun n y => A n (x,y)) (fun y => B (x,y)) :=
    ⟨fun n => (b.bd n).comp (measurable_const.prodMk measurable_id),
      ⟨u,fun n y => hu n (x,y)⟩,hx.mono fun _ hy hu => hy ⟨hs,hu⟩⟩
  exact c.moving bb

lemma col_lim (b : Conv (Ioo d w ×ˢ Ioo d w) A B) :
    Conv (Ioo d w) (fun n => col d (v n) (A n)) (col d w B) := c.row_lim b.swap

#print axioms row_lim
end Approach
end Colouring.Continuum.Large
