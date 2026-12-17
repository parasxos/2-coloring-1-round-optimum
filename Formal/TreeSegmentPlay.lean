module

public import TreeSegmentSlots

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Strip
variable {f : Rule} {r : I} {δ Q:ℝ}

namespace Segment
open Terminal ProjectionEstimates

private lemma play_at (h : Segment f r δ Q) {i j a b c d : I}
    (hi : i < 1) (hj : j < 1) (hb : b < 1) (hc : c < 1) (hn : b ≠ (endLow f))
    (hl : lowPair f (endLow f) (resume f) a b) (hf : farPair f (resume f) b c) :
    played f (resume f) (i,j,a,b,c,d) = pair f (route (plan f (endLow f) (resume f)) (i,j,a,b,c,d)).2.2 := by
  by_cases hh : (resume f) < i ∧ (resume f) < j
  case neg => simp [played,pair,clone,route,plan,perm,hh]
  have hi' := hh.1
  have hj' := hh.2
  have hxi := h.X_lt.trans hi'
  have hxj := h.X_lt.trans hj'
  by_cases hB : (resume f) < b
  · by_cases hC : (resume f) < c
    · have h₁ : f (if (resume f) < a then j else a,j,i) = f (a,j,i) := by
        by_cases hA : (resume f) < a
        · rw [ite_eq_left hA,h.full_bit hxj hj hi',h.full_bit (h.X_lt.trans hA) hj hi']
        rw [ite_eq_right hA]
      have h₂ : f (j,if (resume f) < d then j else i,if (resume f) < d then i else d) = f (j,i,d) := by
        by_cases hD : (resume f) < d
        · rw [ite_eq_left hD,ite_eq_left hD,h.full_bit hxj hj hi',h.full_bit hxj hi hD]
        rw [ite_eq_right hD,ite_eq_right hD]
      simp only [played,pair,clone,route,plan,perm,ite_eq_left hh,ite_eq_left hB,ite_eq_left hC,h₁,h₂]
    · have h₂ : f (i,c,if (resume f) < d then i else d) = f (i,c,d) := by
        by_cases hD : (resume f) < d
        · rw [ite_eq_left hD,h.full_bit hxi hc hi',h.full_bit hxi hc hD]
        rw [ite_eq_right hD]
      by_cases hA : (resume f) < a <;>
        simp only [played,pair,clone,route,plan,perm,ite_eq_left hh,ite_eq_left hB,ite_eq_right hC,hA,
          ite_true,ite_false,h₂]
  by_cases hC : (resume f) < c
  · have h₁ : f (if (resume f) < a then i else a,b,i) = f (a,b,i) := by
      by_cases hA : (resume f) < a
      · rw [ite_eq_left hA,h.full_bit hxi hb hi',h.full_bit (h.X_lt.trans hA) hb hi']
      rw [ite_eq_right hA]
    by_cases hD : (resume f) < d
    · rcases hn.lt_or_gt with he|he
      · simp only [played,pair,clone,route,plan,perm,ite_eq_left hh,ite_eq_right hB,ite_eq_left hC,
          ite_eq_left hD,ite_eq_left (And.intro hD he),h₁,hl he i j hi' hi hj' hj]
      · simp only [played,pair,clone,route,plan,perm,ite_eq_left hh,ite_eq_right hB,ite_eq_left hC,
          ite_eq_left hD,he.not_gt,and_false,ite_false,h₁,h.full_bit he hj hi',h.full_bit he hi hD]
    simp only [played,pair,clone,route,plan,perm,ite_eq_left hh,ite_eq_right hB,ite_eq_left hC,hD,
      false_and,ite_false,h₁]
  by_cases hA : (resume f) < a
  · by_cases hD : (resume f) < d
    · by_cases hq : (outDeg f (b,c):ℝ) < 1-((resume f):ℝ)
      · simp [played,pair,clone,route,plan,perm,hi',hj',hA,hB,hC,hD,hq,hf hq i hi',hf hq a hA]
      · simp [played,pair,clone,route,plan,perm,hi',hj',hA,hB,hC,hD,hq,
          h.far_bit hq hi',h.far_bit hq hD]
    simp [played,pair,clone,route,plan,perm,hi',hj',hA,hB,hC,hD]
  by_cases hD : (resume f) < d <;> simp [played,pair,clone,route,plan,perm,hi',hj',hA,hB,hC,hD]


theorem play_eq (h : Segment f r δ Q) :
    ∀ᵐ x : Sample, played f (resume f) x = pair f (route (plan f (endLow f) (resume f)) x).2.2 := by
  have pq : MeasurePreserving (fun x : Sample => x.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  have pi : MeasurePreserving (fun x : Sample => x.1) volume volume := measurePreserving_fst
  have pj : MeasurePreserving (fun x : Sample => x.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  have pa : MeasurePreserving (fun x : Sample => (x.2.2.1,x.2.2.2.1)) volume volume :=
    ((MeasurePreserving.id volume).prod measurePreserving_fst).comp pq
  have pb : MeasurePreserving (fun x : Sample => (x.2.2.2.1,x.2.2.2.2.1)) volume volume :=
    ((MeasurePreserving.id volume).prod measurePreserving_fst).comp (measurePreserving_snd.comp pq)
  have he : ∀ᵐ i : I, i < 1 := (volume.ae_ne (1:I)).mono fun i hi => lt_of_le_of_ne i.2.2 hi
  filter_upwards [pi.quasiMeasurePreserving.ae he,pj.quasiMeasurePreserving.ae he,
    pa.quasiMeasurePreserving.ae h.low_pair,pb.quasiMeasurePreserving.ae h.far_pair,
    (measurePreserving_fst.comp pb).quasiMeasurePreserving.ae (he.and (volume.ae_ne (endLow f))),
    (measurePreserving_snd.comp pb).quasiMeasurePreserving.ae he] with x hi hj l r hb hc
  exact play_at h hi hj hb.1 hc hb.2 l r

theorem play_preserves (h : Segment f r δ Q) (g : Bool × Bool → ℝ) :
    (∫ x, g (played f (resume f) x)) = ∫ p, g (pair f p) := by
  have pq : MeasurePreserving (fun x : Sample => x.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  have mp := pq.comp (plan_mp h.meas (endLow f) (resume f))
  have hm := (measurable_of_finite g).comp (pair_meas h.meas)
  exact (integral_congr_ae ((play_eq h).mono fun _ e => congrArg g e)).trans
    ((integral_map mp.aemeasurable hm.aestronglyMeasurable).symm.trans
      (congrArg (fun μ => ∫ p, g (pair f p) ∂μ) mp.map_eq))

#print axioms play_preserves

private lemma attained {g : I × I → ℝ} {a : ℝ} (hi : Integrable g volume)
    (he : (∫ x, g x) = a) (hl : ∀ᵐ x, a ≤ g x) : ∀ᵐ x, g x = a := by
  have hn : 0 ≤ᵐ[volume] fun x => g x - a := hl.mono fun _ hx => sub_nonneg.mpr hx
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn (hi.sub (integrable_const a))).mp
    (by rw [integral_sub hi (integrable_const a),he]; simp)
  exact hz.mono fun _ hx => sub_eq_zero.mp hx

theorem average (h : Segment f r δ Q)
    {G : Rule → ℝ} (g : Bool × Bool → ℝ) (hb : ∀ x, ‖g x‖ ≤ 1)
    (he : ∀ u : Rule, Measurable u → G u = ∫ q, g (pair u q))
    (hl : ∀ᵐ z : I × I, G f ≤ G (clone f (resume f) z.1 z.2)) :
    ∀ᵐ z : I × I, G (clone f (resume f) z.1 z.2) = G f := by
  let k := fun z : (I × I) × Tree.Quad => g (pair (clone f (resume f) z.1.1 z.1.2) z.2)
  have mp : MeasurePreserving (fun z : (I × I) × Tree.Quad => (z.1.1,z.1.2,z.2)) volume volume :=
    volume_preserving_prodAssoc
  have hm := (measurable_of_finite g).comp (played_meas h.meas (resume f))
  have hi : Integrable k (volume.prod volume) := Integrable.of_bound
    (hm.comp mp.measurable).aestronglyMeasurable 1 (Eventually.of_forall fun _ => hb _)
  have ex (z : I × I) : G (clone f (resume f) z.1 z.2) = ∫ q, k (z,q) :=
    he _ (clone_meas h.meas _ _ _)
  simp_rw [ex] at hl ⊢
  apply attained hi.integral_prod_left _ hl
  rw [← integral_prod _ hi,he f h.meas,← play_preserves h g]
  exact (integral_map mp.aemeasurable hm.aestronglyMeasurable).symm.trans
    (by rw [mp.map_eq]; rfl)


#print axioms average

end Segment
end Colouring.Continuum.WeightedLayer
