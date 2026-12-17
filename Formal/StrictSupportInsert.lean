module

public import StrictSupportCube
public import TreeChildExterior

@[expose] public section


/-! W02. A generic ordered exchange adds an arm while dropping selected actions at the adjacent position. -/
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


open ResetData
lemma increase {N D R:I→ℝ} {A B H V:Set I} {m t:ℝ}
    (ha:MeasurableSet A) (hb:MeasurableSet B) (hh:MeasurableSet H) (hv:MeasurableSet V)
    (hn:Integrable N volume) (hd:Integrable D volume) (hr:Integrable R volume)
    (he:V≤ᵐ[volume] B) (hm:m≤volume.real (A∪H)) (ht:volume.real B ≤ 1-t)
    (hu:∀ᵐ z:I,z∈H → 0≤R z ∧ N z-t≤R z)
    (hw:worth N D (A∪H) (B \ V)≤worth N D A B) :
    (∫ z in V,D z-(1-m)) ≤ ∫ z in H,R z := by
  have he' : (B∩V)=ᵐ[volume] V := he.mono fun _ h => ⟨And.right,fun hz => ⟨h hz,hz⟩⟩
  have h₀ : A∪H=A∪(H \ A) := by ext;simp
  have h₁ : B \ V=B \ (B∩V) := by ext;simp
  have h₂ : Disjoint A (H \ A) := disjoint_left.mpr fun _ hl hr => hr.2 hl
  have he₁ := measureReal_congr he'
  have he₂ := setIntegral_congr_set (f:=D) he'
  have h₃ : (∫ z in H \ A,N z-t) ≤ ∫ z in H,R z := by
    refine le_trans (setIntegral_mono_on_ae (hn.sub (integrable_const _)).integrableOn
      hr.integrableOn (hh.diff ha) ?_) (setIntegral_mono_set hr.integrableOn ?_
      (show H \ A ≤ᵐ[volume] H from Eventually.of_forall fun _ h => h.1))
    · filter_upwards [hu] with z hz h
      exact (hz h.1).2
    rw [EventuallyLE,ae_restrict_iff' hh]
    filter_upwards [hu] with z hz h
    exact (hz h).1
  unfold worth at hw
  rw [h₀,h₁,measureReal_union h₂ (hh.diff ha),setIntegral_union h₂ (hh.diff ha)
    hn.integrableOn hn.integrableOn,measureReal_sdiff inter_subset_left (hb.inter hv),
    setIntegral_sdiff (hb.inter hv) hd.integrableOn inter_subset_left,he₁,he₂] at hw
  rw [h₀,measureReal_union h₂ (hh.diff ha)] at hm
  rw [integral_sub hn.integrableOn (integrable_const _),setIntegral_const,smul_eq_mul] at h₃
  rw [integral_sub hd.integrableOn (integrable_const _),setIntegral_const,smul_eq_mul]
  linarith only [hw,h₃,mul_le_mul_of_nonneg_right hm (show 0≤volume.real V from measureReal_nonneg),
    mul_le_mul_of_nonneg_right ht (show 0≤volume.real (H \ A) from measureReal_nonneg)]

lemma mass_union {A S:Set I} {s:ℝ}  (hs:MeasurableSet S)
    (ht:S⊆Iio (σ l)) (hf:Ioi (σ l) ≤ᵐ[volume] A) (h:volume.real S=s) :
    (l:ℝ)+s≤volume.real (A∪S) := by
  have hh : Disjoint (Ioi (σ l)) S := disjoint_left.mpr fun z h h' => (show σ l<z from h).not_gt (ht h')
  have he : Ioi (σ l)∪S≤ᵐ[volume] A∪S := hf.mono fun _ hx h => h.imp_left hx
  have hm := len_ae he
  rwa [measureReal_union hh hs,h,length,unitInterval.coe_symm_eq,sub_sub_cancel] at hm

#print axioms increase


end Colouring.Continuum.Residual.Arms
