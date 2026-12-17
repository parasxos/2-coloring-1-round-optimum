module

public import StrictEulerPrefix

@[expose] public section


/-! R10. An ordered comparison on the original rule, with an integrated charge for imperfect exterior prices. -/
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
def worth (N D:I→ℝ) (A O:Set I) :=
  volume.real A+volume.real O-volume.real A*volume.real O-(∫ z in A,N z)-(∫ z in O,D z)

lemma gain {N D E:I→ℝ} {A O H:Set I} {r:I} {C h:ℝ}
    (ha:MeasurableSet A) (ho:MeasurableSet O) (hh:MeasurableSet H)
    (hn:Integrable N volume) (hd:Integrable D volume) (he:Integrable E volume)
    (hb:A≤ᵐ[volume] Ioi r) (hu:volume.real (O \ H)≤(r:ℝ)-h)
    (hn':∀ᵐ z:I, r<z → N z≤1-(r:ℝ))
    (hd':∀ᵐ z:I, z∈H → C ≤ D z + E z) (hp:∀ z,0≤E z)
    (hw:worth N D (Ioi r) (O \ H) ≤ worth N D A O) :
    (C-(r:ℝ))*volume.real (O∩H) ≤
      (volume.real (O∩H)-h)*(1-(r:ℝ)-volume.real A)+(∫ z in H,E z) := by
  let B:=Ioi r
  have hn₁ : (∫ z in Ioi r,N z)-(∫ z in A,N z) ≤
      (∫ _ in Ioi r,1-(r:ℝ))-(∫ _ in A,1-(r:ℝ)) := by
    rw [← integral_indicator measurableSet_Ioi,← integral_indicator ha,
      ← integral_indicator measurableSet_Ioi,← integral_indicator ha,
      ← integral_sub (hn.indicator measurableSet_Ioi) (hn.indicator ha),
      ← integral_sub ((integrable_const _).indicator measurableSet_Ioi)
        ((integrable_const _).indicator ha)]
    refine integral_mono_ae ((hn.indicator measurableSet_Ioi).sub (hn.indicator ha))
      (((integrable_const _).indicator measurableSet_Ioi).sub ((integrable_const _).indicator ha)) ?_
    filter_upwards [hb,hn'] with z hz hz'
    by_cases h : z∈A
    · simp [indicator_of_mem h,indicator_of_mem (hz h)]
    rw [indicator_of_notMem h,indicator_of_notMem h,sub_zero,sub_zero]
    by_cases h' : z∈Ioi r
    · simpa only [indicator_of_mem h'] using hz' h'
    simp [indicator_of_notMem h']
  rw [setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,length] at hn₁
  have hd₁ : (∫ _ in O∩H,C) ≤ (∫ z in O∩H,D z+E z) :=
    setIntegral_mono_on_ae (integrable_const _) ((hd.add he).integrableOn) (ho.inter hh)
      (hd'.mono fun _ hz h => hz h.2)
  rw [setIntegral_const,smul_eq_mul,integral_add hd.integrableOn he.integrableOn] at hd₁
  have hd₂ := setIntegral_mono_set he.integrableOn (ae_of_all _ hp)
    (show O∩H ≤ᵐ[volume] H from Eventually.of_forall fun _ h => h.2)
  have he' : (∫ z in O∩H,D z) = (∫ z in O,D z) - (∫ z in O \ H,D z) := by
    rw [← setIntegral_sdiff (ho.diff hh) hd.integrableOn sdiff_subset,sdiff_sdiff_right_self]
  have hv : volume.real (O \ H)=volume.real O-volume.real (O∩H) := by
    rw [← measureReal_sdiff inter_subset_left (ho.inter hh)]
    congr 1;ext;simp
  have hh' : volume.real A≤1-(r:ℝ) := (len_ae hb).trans_eq (length r)
  unfold worth at hw
  rw [length] at hw
  have hc := mul_nonneg (sub_nonneg.mpr hh') (sub_nonneg.mpr hu)
  rw [hv] at hc hw
  linarith only [hw,hc,hn₁,hd₁,hd₂,he']

#print axioms gain


end Colouring.Continuum.Residual.Arms
