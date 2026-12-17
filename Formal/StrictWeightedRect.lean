module

public import StrictWeightedAction

@[expose] public section


/-! W07. Inclusion and exclusion of the first and second removed coordinates. -/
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

lemma rectangle {V:Pair→ℝ} (hv:Bounded V) (g:Rule) (l:I) :
    (∫ v in smaller g l ×ˢ smaller g l,V v)=
    (∫ v in J g l ×ˢ J g l,V v) - (∫ v in initial g l ×ˢ J g l,V v) -
    (∫ v in J g l ×ˢ initial g l,V v) + (∫ v in initial g l ×ˢ initial g l,V v) := by
  have he (A:Set I) (ha:MeasurableSet A) : (∫ v in smaller g l ×ˢ A,V v)=
      (∫ v in J g l ×ˢ A,V v)-(∫ v in initial g l ×ˢ A,V v) := by
    have hc : smaller g l ×ˢ A=(J g l ×ˢ A) \ (initial g l ×ˢ A) := by
      ext v
      simp only [smaller,mem_prod,Set.mem_sdiff]
      tauto
    rw [hc]
    apply setIntegral_sdiff ((H_meas ..).prod ha) hv.int.integrableOn (Set.prod_mono (H_J ..) (Set.Subset.refl _))
  have hs : smaller g l ×ˢ smaller g l=(smaller g l ×ˢ J g l) \ (smaller g l ×ˢ initial g l) := by
    ext v
    simp only [smaller,mem_prod,Set.mem_sdiff]
    tauto
  rw [hs,setIntegral_sdiff ((smaller_meas ..).prod (H_meas ..)) hv.int.integrableOn
    (Set.prod_mono (Set.Subset.refl _) (H_J ..)),he _ measurableSet_Ioo,he _ (H_meas ..)]
  ring

variable (d:Regime g h l)
include a b c d
lemma cut_zero {S:Set I} (hs:MeasurableSet S) (ht:S⊆J g l) :
    (∫ v in S ×ˢ initial g l,cutIn g h l v*price g)=0 := by
  refine integral_eq_zero_of_ae ?_
  rw [EventuallyEq,ae_restrict_iff' (hs.prod (H_meas ..))]
  filter_upwards [cut_in a b c d,in_region a b c d] with v hv he hz
  have hi := ht hz.1
  have hw := (H_J ..) hz.2
  have hn : v∉{v |inDeg g v≤l} :=
    fun h => (he hi hw h).2 (d.phase.sb hz.2)
  rw [(hv hi hw).1,incomingTrace,indicator_of_notMem hn,mul_zero,zero_mul,Pi.zero_apply]

lemma cut_total :
    (∫ v in initial g l ×ˢ J g l,cutIn g h l v*price g)=
      cRank g l^2*cols g l*price g := by
  have hh := prior_bd c.blocks.meas (show MeasurableSet (initial g l) from H_meas ..)
  have hm : volume.real (initial g l) = cRank g l := H_mass d.phase.pos.le d.phase.size
  rw [integral_mul_const]
  congr 1
  erw [Measure.volume_eq_prod (α:=I) (β:=I),setIntegral_prod _ hh.int.integrableOn]
  trans ∫ _ in initial g l,cRank g l*cols g l
  · refine setIntegral_congr_ae (H_meas ..) ?_
    filter_upwards [ae_fwd (cut_in a b c d),d.levels] with x hx hd hi
    rw [←(hd hi).1,P₀,Strip.row,←integral_const_mul]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [hx] with y hy hj
    exact (hy hi.1 hj).1
  rw [setIntegral_const,smul_eq_mul,hm]
  ring

#print axioms cut_total


end Colouring.Continuum.Residual.Arms
