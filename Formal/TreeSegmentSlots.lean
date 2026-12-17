module

public import TreeSegmentHigh

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Strip
variable {f : Rule} {r : I} {δ Q:ℝ}

namespace Segment
variable (d:Segment f r δ Q)
include d

lemma saturated :
    ∀ᵐ a,a<lowerCut f → ∀ i,resume f< i → i<1 → threshold f (a,i)=upperTrace f a := by
  filter_upwards [ae_fwd d.edge] with a ha hu i hi hi'
  obtain ⟨z,hz,hz',hh⟩:=choose_rank hi ha
  exact le_antisymm (threshold_le_upperTrace _ _ hi') ((hh hu hz).symm.trans_le
    (threshold_mono d.alt (show (a,z)≤(a,i) from ⟨le_rfl,hz'.le⟩)))

lemma low_pair : ∀ᵐ p:I×I,ProjectionEstimates.lowPair f (endLow f) (resume f) p.1 p.2 := by
  have ne : ∀ᵐ p : I × I, p.2 ≠ upperTrace f p.1 := Terminal.graph_null (upperTrace_mono d.alt).measurable
  filter_upwards [ne,measurePreserving_fst.quasiMeasurePreserving.ae d.saturated] with p hn hs
  intro hb i j hi hi' hj hj'
  by_cases ha : p.1 < lowerCut f
  · have eq (z : I) (hz : resume f < z) (hz' : z < 1) :
        f (p.1,p.2,z) = true ↔ p.2 < upperTrace f p.1 := by
      rw [← hs ha z hz hz']
      exact ⟨fun he => lt_of_le_of_ne (threshold_of_bit d.alt he)
        (fun h' => hn (h'.trans (hs ha z hz hz'))),bit_of_lt d.alt⟩
    exact Bool.eq_iff_iff.mpr ((eq _ hi hi').trans (eq _ hj hj').symm)
  obtain ⟨x,hx'⟩ := lt_iSup_iff.mp hb
  obtain ⟨hx,hx'⟩ := lt_iSup_iff.mp hx'
  obtain ⟨y,hy,hy',hy''⟩ := choose_rank hx d.saturated
  have he : y ≤ p.1 := hy'.le.trans (le_of_not_gt ha)
  have hl : p.2 < upperTrace f y := hx'.trans_le (upperTrace_mono d.alt hy.le)
  have eq (z : I) (hz : resume f < z) (hz' : z < 1) : f (p.1,p.2,z) = true :=
    bit_of_lt d.alt ((hl.trans_eq (hy'' hy' z hz hz').symm).trans_le
      (threshold_mono d.alt (show (y,z) ≤ (p.1,z) from ⟨he,le_rfl⟩)))
  exact (eq _ hi hi').trans (eq _ hj hj').symm

lemma far_pair : ∀ᵐ p:I×I,ProjectionEstimates.farPair f (resume f) p.1 p.2 := by
  filter_upwards [ae_before (show ∀ᵐ p:T,_ from d.response),
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (1:I))] with p hp hn
  intro hD i hi
  obtain ⟨x,hx,hx',he⟩ := choose_rank hi hp
  apply Bool.le_iff_imp.mp (d.alt hx'.le le_rfl le_rfl)
  apply he.mpr
  change (inDeg f (x,p.1):ℝ)+outDeg f p ≤ _
  have hn := d.high_incoming (d.X_lt.trans hx) (lt_of_le_of_ne (show p.1≤1 from p.1.2.2) hn)
  linarith only [hn,hD,d.m_ge,d.short]

lemma far_bit {b c i : I}
    (hd : ¬(outDeg f (b,c):ℝ) < 1-(resume f:ℝ)) (hi : resume f < i) : f (b,c,i) = true := by
  by_contra hn
  have he : (outDeg f (b,c):ℝ) ≤ 1-(i:ℝ) :=
    value_upper (flipOuter_alt d.alt) (i:=c) (x:=b) (z:=i) hn
  exact hd (he.trans_lt (sub_lt_sub_left (show (resume f:ℝ) < i from hi) 1))

lemma trace_early {x:I} (hx:(x:ℝ)<plateauCut f) (hi:inverseTrace f x≤(r:ℝ)+topLength (flipOuter f))
    {i:I} (he:resume f< i) (he':i<1) : 1-inverseTrace f x ≤ (inDeg f (x,i):ℝ) := by
  have hq : inverseTrace f x < q f := by
    unfold topLength at hi
    rw [d.edge_len] at hi
    linarith only [hi,d.short,d.m_ge,show plateauCut (flipOuter f)=(resume f:ℝ) from rfl]
  obtain ⟨z,hz,hz',hh⟩ := regular_between (show 0 ≤ inverseTrace f x from measureReal_nonneg)
    hq (lowerCut f).2.2 d.saturated
  have hup : x<upperTrace f z :=
    lt_of_not_ge (fun h=>hz.not_ge (le_inverseTrace d.alt h))
  have hm : MeasurableSet {a:I|upperTrace f a≤x} :=
    measurableSet_le (upperTrace_mono d.alt).measurable measurable_const
  rw [←probReal_univ (μ:=volume (α:=I)),inverseTrace,←measureReal_compl hm]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [d.saturated] with y hy h'
  apply bit_of_lt d.alt
  by_cases hu:y<lowerCut f
  · rw [hy hu i he he']
    exact lt_of_not_ge h'
  have hez : z ≤ y := (show z<lowerCut f from hz').le.trans (le_of_not_gt hu)
  exact (hup.trans_eq (hh hz' i he he').symm).trans_le
    (threshold_mono d.alt (show (z,i)≤(y,i) from ⟨hez,le_rfl⟩))

#print axioms trace_early
end Segment
end Colouring.Continuum.WeightedLayer
