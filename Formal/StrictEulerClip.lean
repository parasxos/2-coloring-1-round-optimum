module

public import StrictEulerCap

@[expose] public section


/-! R10. Cap the monotone majorant on the large arm without changing its initial average. -/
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


variable {S:ℝ} (hs:S*Large.gap g^2 ≤ bCut f*(Large.gap g-bCut f))
    (hα:height g l+Large.gap g ≤ α g l) {R:I→ℝ} (hb:Bounded R) (hr:AntitoneOn R (J g l))
    (hp:∀ᵐ y:I,y∈H g l (β g l) → R y∈Icc 0 (leftCost g l y))

include a b c hs hα hr hp
lemma risk (hy:y∈H g l (height g l+Large.gap g)) : R y≤U₀ g l S := by
  let A:=H g l (height g l+Large.gap g)
  let B:=leftSet g l
  have ha:=H_meas g l (height g l+Large.gap g)
  have hc:=H_meas g l (β g l)
  have he : (∫ _ in B \ A,R y) ≤ ∫ x in B \ A,leftCost g l x := by
    refine setIntegral_mono_on_ae (integrable_const _) (left_bd a.flat.meas l).int.integrableOn
      (hc.diff ha) ?_
    filter_upwards [hp] with x hx h
    exact (H_anti hr h hy).trans (hx h.1).2
  have hi : 0 ≤ ∫ x in A,leftCost g l x := by
    apply integral_nonneg_of_ae
    rw [EventuallyLE,ae_restrict_iff' ha]
    filter_upwards [left_range a b c] with x hx h
    exact (hx (H_sub c.right.le h)).1
  have hu : A⊆B := H_sub c.right.le
  rw [setIntegral_const,smul_eq_mul,measureReal_sdiff hu ha,
    H_mass (β_pos a c).le (β_cap _ _),H_mass (h_pos a c).le (c.right.le.trans (β_cap _ _)),
    setIntegral_sdiff ha (left_bd a.flat.meas l).int.integrableOn hu] at he
  apply le_of_mul_le_mul_left _ (j_pos c)
  refine le_trans ?_ (A_cap a b c hs hα)
  rw [show j₀ g l=β g l-(height g l+Large.gap g) by unfold j₀;ring]
  exact he.trans (sub_le_self _ hi)

include hb
lemma clipped : ∃ T:I→ℝ, Integrable T volume ∧
    (∀ᵐ y:I,y∈leftSet g l → T y≤leftCost g l y ∧ T y≤U₀ g l S) ∧
    β g l*avg g l R ≤ ∫ y in leftSet g l,T y := by
  let T:=fun y => min (R y) (U₀ g l S)
  have hi : Integrable T volume := hb.int.inf (integrable_const _)
  have ht : Bounded T := by
    obtain ⟨k,hk⟩ := hb.bound
    refine ⟨hb.meas.min measurable_const,max k |U₀ g l S|,fun y => ?_⟩
    rcases le_total (R y) (U₀ g l S) with e|e
    · simpa only [T,min_eq_left e] using (hk y).trans (le_max_left k |U₀ g l S|)
    simp [T,min_eq_right e]
  have hm : AntitoneOn T (J g l) := fun _ hx _ hy h =>
    min_le_min (hr hx hy h) le_rfl
  have he : avg g l R=avg g l T := by
    unfold avg
    congr 1
    refine setIntegral_congr_fun (H_meas _ _ _) fun y hy => ?_
    exact (min_eq_left (risk a b c hs hα hr hp hy)).symm
  refine ⟨T,hi,?_,he.symm ▸ avg_bound a c ht hm⟩
  filter_upwards [hp] with y hy h
  exact ⟨(min_le_left _ _).trans (hy h).2,min_le_right _ _⟩

#print axioms clipped


end Colouring.Continuum.Residual.Arms
