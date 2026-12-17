module

public import StrictEulerArmCost

@[expose] public section


/-! R10. The exact unfilled area viewed from the two ordered arms. -/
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


abbrev FC (g:Rule) (l:I) := Strip.fullCols (lowerCut g) (σ l) (centralTrace g l)
lemma set_same {S T:Set I} (hs:MeasurableSet S) (ht:MeasurableSet T) (he:S⊆T)
    (hh:volume.real S=volume.real T) : S=ᵐ[volume] T := by
  have hm : volume (T \ S)=0 := by
    have hu : volume.real (T \ S)=0 := by rw [measureReal_sdiff he hs,hh,sub_self]
    exact (ENNReal.toReal_eq_zero_iff _).mp hu |>.resolve_right (measure_ne_top _ _)
  filter_upwards [ae_iff.mpr (show volume {x:I|¬x∉T \ S}=0 by simp;exact hm)] with x hx
  exact ⟨fun h => he h,fun h => by_contra fun e => hx ⟨h,e⟩⟩

include a c
lemma left_eq : H g l (β g l)=ᵐ[volume] J g l \ FC g l := by
  have hm : MeasurableSet (FC g l) := fullCols_meas (central_bd a.flat.meas l) _ _
  have hc : FC g l⊆ J g l := fun _ h => h.1
  apply set_same (H_meas _ _ _) (measurableSet_Ioo.diff hm)
  · intro y hy
    exact ⟨hy.1,fun h => (nA_strict a hy).ne (sub_eq_zero.mpr h.2.symm).symm⟩
  rw [H_mass (β_pos a c).le (β_cap g l),measureReal_sdiff hc hm,massIoo (child_gap a c.blocks).1.le]
  rfl

lemma right_eq : H g l (α g l)=ᵐ[volume] J g l \ F g l := by
  have hm : MeasurableSet (F g l) := fullRows_meas (central_bd a.flat.meas l) _ _
  have hc : F g l⊆ J g l := fun _ h => h.1
  apply set_same (H_meas _ _ _) (measurableSet_Ioo.diff hm)
  · intro y hy
    exact ⟨hy.1,fun h => (M_strict a hy).ne (sub_eq_zero.mpr h.2.symm).symm⟩
  rw [H_mass (α_pos c).le (α_cap g l),measureReal_sdiff hc hm,massIoo (child_gap a c.blocks).1.le]
  rfl

lemma slack : (∫ y in H g l (β g l), α g l - nA g l y) = E g l := by
  have hm : MeasurableSet (FC g l) := fullCols_meas (central_bd a.flat.meas l) _ _
  have hc : FC g l⊆ J g l := fun _ h => h.1
  have he : (∫ y in FC g l, nA g l y)=0 := setIntegral_eq_zero_of_forall_eq_zero
    (fun _ h => sub_eq_zero.mpr h.2.symm)
  rw [integral_sub (integrable_const _) (nA_bd a.flat.meas l).int.integrableOn,
    setIntegral_const,smul_eq_mul,H_mass (β_pos a c).le (β_cap g l),setIntegral_congr_set (left_eq a c),
    setIntegral_sdiff hm (nA_bd a.flat.meas l).int.integrableOn hc,he,sub_zero,
    show (∫ y in J g l,nA g l y) = dM g l from missing_col a.flat.meas _,mul_comm]
  rfl

lemma right_slack : (∫ x in H g l (α g l), β g l - M g l x) = E g l := by
  have hm : MeasurableSet (F g l) := fullRows_meas (central_bd a.flat.meas l) _ _
  have hc : F g l⊆ J g l := fun _ h => h.1
  have he : (∫ x in F g l, M g l x)=0 := setIntegral_eq_zero_of_forall_eq_zero
    (fun _ h => sub_eq_zero.mpr h.2.symm)
  rw [integral_sub (integrable_const _) (M_bd a.flat.meas l).int.integrableOn,
    setIntegral_const,smul_eq_mul,H_mass (α_pos c).le (α_cap g l),setIntegral_congr_set (right_eq a c),
    setIntegral_sdiff hm (M_bd a.flat.meas l).int.integrableOn hc,he,sub_zero]
  rfl

#print axioms slack
#print axioms right_slack


end Colouring.Continuum.Residual.Arms
