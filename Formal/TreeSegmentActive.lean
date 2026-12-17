module

public import TreeSegmentFix

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Strip
variable {f : Rule} {r : I} {δ Q:ℝ}

namespace Segment

open Terminal
variable {k:Rule}

lemma guard_flip (h:Guard f k) : Guard (flipOuter f) (flipOuter k) :=
  (reverse_outer.quasiMeasurePreserving.ae h).mono fun v hv h=>hv h.symm

lemma costs (hl:r<lowerCut f) (hr:Pinned f r)
    (he:∀ᵐ v:T,v.1<lowerCut f → k v=f v) :
    ∀ᵐ v:Pair,(inDeg f v:ℝ)≠1 → (inDeg k v:ℝ)≤1-(r:ℝ) := by
  filter_upwards [ae_before hr,ae_before he] with v hv hh h
  rw [←length]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hv,hh,volume.ae_ne r] with x hx he hn hy
  exact lt_of_le_of_ne (α := I) (le_of_not_gt fun h' => h (hx h'
    ((he (h'.trans hl)).symm.trans hy))) hn.symm

lemma active_side (hf:Measurable f) (ha:Alternating f) (hs:OneAtTies (1-(r:ℝ)) f)
    (hp:0<r) (hl:r<lowerCut f) (hr:Pinned f r)
    (he:∀ᵐ v:T,v.1<lowerCut f → k v=f v) :
    ∀ᵐ v:T,(inDeg f v.2:ℝ)=1 → incident k v ≤ 1-(r:ℝ) := by
  have mh : MeasurePreserving (Prod.snd : T→I×I) volume volume := measurePreserving_snd
  filter_upwards [Residual.Arms.at_first (costs hl hr he),pair_bits hf,
    show ∀ᵐ v:T,_ from hs,
    mh.quasiMeasurePreserving.ae (ae_after he),mh.quasiMeasurePreserving.ae hs.out_positive_le,
    mh.quasiMeasurePreserving.ae (measurePreserving_snd.quasiMeasurePreserving.ae (volume.ae_ne (1:I))),
    mh.quasiMeasurePreserving.ae (measurePreserving_fst.quasiMeasurePreserving.ae
      (volume.ae_ne (lowerCut f)))] with v h₀ hh hv h₁ h₂ hz hy h
  have h₃ : (inDeg f (v.1,v.2.1):ℝ) ≠ 1 := by
    intro ht
    have hu : (inDeg f (v.1,v.2.1):ℝ)+outDeg f v.2≤1-(r:ℝ):=hv.mp (hh.1 h)
    linarith only [hu,ht,(outDeg f v.2).2.1,show (0:ℝ)<r from hp]
  have h₄ : (outDeg f v.2:ℝ)=0 := by
    by_contra ht
    have hu:=h₂ ht
    linarith only [h,hu,show (0:ℝ)<r from hp]
  have h₅ : v.2.1 < lowerCut f := lt_of_le_of_ne ((le_lowerTrace_of_inDeg_one ha h).trans
    (lower_le_cut (lt_of_le_of_ne v.2.2.2.2 hz))) hy
  have h₆ : (outDeg k v.2:ℝ)=(outDeg f v.2:ℝ) := by
    apply measureReal_congr
    filter_upwards [h₁] with z h'
    exact iff_of_eq (congrArg (·=true) (h' h₅))
  change (inDeg k (v.1,v.2.1):ℝ)+outDeg k v.2 ≤ _
  rw [h₆,h₄,add_zero]
  exact h₀ h₃

lemma pinned_reset (hp:0<r) (hl:r<lowerCut f) (hr:Pinned f r)
    (he:∀ᵐ v:T,v.1<lowerCut f → k v=f v) (hg:Guard f k) :
    Pinned k r ∧ volume.real (selected k)=volume.real (selected f) := by
  have hh : ∀ᵐ v:Pair,(inDeg f v:ℝ)=1 → (inDeg k v:ℝ)=1 := by
    filter_upwards [ae_before hg] with v hv h
    change volume.real {z|k (z,v)=true}=1
    rw [←probReal_univ (μ:=volume (α:=I))]
    apply measureReal_congr
    filter_upwards [hv] with z hz
    exact iff_of_true (hz (Or.inl h)) (mem_univ _)
  constructor
  · filter_upwards [hr,he,measurePreserving_snd.quasiMeasurePreserving.ae hh] with v hv he hh hi h'
    exact hh (hv hi ((he (hi.trans hl)).symm.trans h'))
  apply measureReal_congr
  filter_upwards [hh,costs hl hr he] with v hv ht
  exact ⟨fun h=>by_contra fun hn=>by
    change (inDeg k v:ℝ)=1 at h
    linarith only [ht hn,h,show (0:ℝ)<r from hp],hv⟩

#print axioms active_side
#print axioms pinned_reset
end Segment
end Colouring.Continuum.WeightedLayer
