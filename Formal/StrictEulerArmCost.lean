module

public import StrictEulerData

@[expose] public section


/-! R10. The ordered inequalities strictly separate the missing traces and cap both directional errors. -/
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


lemma H_anti {R:I→ℝ} {w r:ℝ} (hr:AntitoneOn R (J g l))
    (hx:x∈H g l r \ H g l w) (hy:y∈H g l w) : R y≤R x := by
  refine hr hx.1.1 hy.1 ?_
  exact le_of_not_gt fun h => hx.2 ⟨hx.1.1,hy.2.trans h⟩

include c
lemma α_pos : 0<α g l := c.pos.trans c.left
include a
lemma β_pos : 0<β g l := (add_pos c.pos (sub_pos.mpr
  (show t g<q g by rw [a.t_eq,a.q_eq];exact a.active.proj.less))).trans c.right

lemma avg_bound {R:I→ℝ} (hb:Bounded R) (hr:AntitoneOn R (J g l)) :
    β g l*avg g l R ≤ ∫ y in H g l (β g l), R y := by
  let w := height g l+Large.gap g
  let A := H g l w
  let B := H g l (β g l)
  have hw : 0<w := add_pos c.pos (sub_pos.mpr (show t g<q g by
    rw [a.t_eq,a.q_eq];exact a.active.proj.less))
  have hs : A⊆B := H_sub c.right.le
  have hm := H_mass hw.le (c.right.le.trans (β_cap g l))
  have he : (∫ y in A, R y)=w*avg g l R := (mul_div_cancel₀ _ hw.ne').symm
  have hl : (∫ _ in B \ A, avg g l R) ≤ ∫ x in B \ A,R x := by
    refine setIntegral_mono_on (integrable_const _) hb.int.integrableOn
      ((H_meas _ _ _).diff (H_meas _ _ _)) ?_
    intro x hx
    have hu : (∫ y in A,R y) ≤ ∫ _ in A,R x :=
      setIntegral_mono_on hb.int.integrableOn (integrable_const _)
        (H_meas _ _ _) fun y hy => H_anti hr hx hy
    rw [he,setIntegral_const,smul_eq_mul,hm] at hu
    exact le_of_mul_le_mul_left hu hw
  rw [setIntegral_const,smul_eq_mul,measureReal_sdiff hs (H_meas _ _ _),
    setIntegral_sdiff (H_meas _ _ _) hb.int.integrableOn hs,
    H_mass (β_pos a c).le (β_cap g l),hm] at hl
  dsimp only [A,B,w] at he hl
  linarith only [he,hl]

include b
lemma left_arm : ∀ᵐ y:I, y∈H g l (β g l) → height g l<nA g l y ∧
    α g l-height g l-Large.gap g ≤ P₀ g l y := by
  filter_upwards [left_pair_cost a b c] with y hy hx
  have he := hy hx.1
  have hm := nA_strict a hx
  have h₀ := mul_pos (sub_pos.mpr c.left) hm
  have hh : height g l < nA g l y := by
    by_contra! h
    rw [max_eq_right (sub_nonpos.mpr h),zero_mul] at he
    exact h₀.not_ge he
  rw [max_eq_left (sub_nonneg.mpr hh.le)] at he
  have hp := pos_of_mul_pos_right (h₀.trans_le he) (sub_nonneg.mpr hh.le)
  exact ⟨hh,sub_le_iff_le_add.mpr (le_of_mul_le_mul_left
    (show nA g l y * (α g l-height g l) ≤ nA g l y * (P₀ g l y+Large.gap g)
      by linarith only [he,mul_pos c.pos hp]) hm)⟩

lemma right_arm : ∀ᵐ x:I,x∈H g l (α g l) → height g l<M g l x ∧
    β g l-height g l-Large.gap g ≤ kLength g l x := by
  filter_upwards [right_pair_cost a b c] with x hx hy
  have he := hx hy.1
  have hm := M_strict a hy
  have h₀ := mul_pos (show 0<β g l-height g l-Large.gap g by linarith only [c.right]) hm
  exact ⟨sub_pos.mp (pos_of_mul_pos_left (h₀.trans_le he) (T_nn g l x)),
    le_of_mul_le_mul_right (by linarith only [he,mul_nonneg c.pos.le (T_nn g l x)]) hm⟩

#print axioms avg_bound
#print axioms left_arm
#print axioms right_arm


end Colouring.Continuum.Residual.Arms
