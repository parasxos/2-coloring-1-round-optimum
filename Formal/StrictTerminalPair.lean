module

public import StrictTerminalSections

@[expose] public section


/-!
P09. Two auxiliary ranks suffice for exact preservation of the
distribution of consecutive bits. In particular no ordered limiting
replacement or concentration of a signed density is needed.
-/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Terminal
open ProjectionEstimates
variable {f : Rule} {e X m : I}

def pair (f : Rule) (p : Tree.Quad) := (f (p.1,p.2.1,p.2.2.1),f p.2)
def played (f : Rule) (m : I) (x : Sample) := pair (clone f m x.1 x.2.1) x.2.2

private lemma play_at (h : ProjectionEstimates f e X m) {i j a b c d : I}
    (hi : i < 1) (hj : j < 1) (hb : b < 1) (hc : c < 1) (hn : b ≠ X)
    (hl : lowPair f X m a b) (hf : farPair f m b c) :
    played f m (i,j,a,b,c,d) = pair f (route (plan f X m) (i,j,a,b,c,d)).2.2 := by
  by_cases hh : m < i ∧ m < j
  case neg => simp [played,pair,clone,route,plan,perm,hh]
  have hi' := hh.1
  have hj' := hh.2
  have hxi := h.X_lt.trans hi'
  have hxj := h.X_lt.trans hj'
  by_cases hB : m < b
  · by_cases hC : m < c
    · have h₁ : f (if m < a then j else a,j,i) = f (a,j,i) := by
        by_cases hA : m < a
        · rw [ite_eq_left hA,h.full_bit hxj hj hi',h.full_bit (h.X_lt.trans hA) hj hi']
        rw [ite_eq_right hA]
      have h₂ : f (j,if m < d then j else i,if m < d then i else d) = f (j,i,d) := by
        by_cases hD : m < d
        · rw [ite_eq_left hD,ite_eq_left hD,h.full_bit hxj hj hi',h.full_bit hxj hi hD]
        rw [ite_eq_right hD,ite_eq_right hD]
      simp only [played,pair,clone,route,plan,perm,ite_eq_left hh,ite_eq_left hB,ite_eq_left hC,h₁,h₂]
    · have h₂ : f (i,c,if m < d then i else d) = f (i,c,d) := by
        by_cases hD : m < d
        · rw [ite_eq_left hD,h.full_bit hxi hc hi',h.full_bit hxi hc hD]
        rw [ite_eq_right hD]
      by_cases hA : m < a <;>
        simp only [played,pair,clone,route,plan,perm,ite_eq_left hh,ite_eq_left hB,ite_eq_right hC,hA,
          ite_true,ite_false,h₂]
  by_cases hC : m < c
  · have h₁ : f (if m < a then i else a,b,i) = f (a,b,i) := by
      by_cases hA : m < a
      · rw [ite_eq_left hA,h.full_bit hxi hb hi',h.full_bit (h.X_lt.trans hA) hb hi']
      rw [ite_eq_right hA]
    by_cases hD : m < d
    · rcases hn.lt_or_gt with he|he
      · simp only [played,pair,clone,route,plan,perm,ite_eq_left hh,ite_eq_right hB,ite_eq_left hC,
          ite_eq_left hD,ite_eq_left (And.intro hD he),h₁,hl he i j hi' hi hj' hj]
      · simp only [played,pair,clone,route,plan,perm,ite_eq_left hh,ite_eq_right hB,ite_eq_left hC,
          ite_eq_left hD,he.not_gt,and_false,ite_false,h₁,h.full_bit he hj hi',h.full_bit he hi hD]
    simp only [played,pair,clone,route,plan,perm,ite_eq_left hh,ite_eq_right hB,ite_eq_left hC,hD,
      false_and,ite_false,h₁]
  by_cases hA : m < a
  · by_cases hD : m < d
    · by_cases hq : (outDeg f (b,c):ℝ) < 1-(m:ℝ)
      · simp [played,pair,clone,route,plan,perm,hi',hj',hA,hB,hC,hD,hq,hf hq i hi',hf hq a hA]
      · simp [played,pair,clone,route,plan,perm,hi',hj',hA,hB,hC,hD,hq,
          h.far_bit hq hi',h.far_bit hq hD]
    simp [played,pair,clone,route,plan,perm,hi',hj',hA,hB,hC,hD]
  by_cases hD : m < d <;> simp [played,pair,clone,route,plan,perm,hi',hj',hA,hB,hC,hD]


theorem play_eq (h : ProjectionEstimates f e X m) :
    ∀ᵐ x : Sample, played f m x = pair f (route (plan f X m) x).2.2 := by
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
    (measurePreserving_fst.comp pb).quasiMeasurePreserving.ae (he.and (volume.ae_ne X)),
    (measurePreserving_snd.comp pb).quasiMeasurePreserving.ae he] with x hi hj l r hb hc
  exact play_at h hi hj hb.1 hc hb.2 l r

lemma pair_meas (hf : Measurable f) : Measurable (pair f) :=
  (hf.comp (by fun_prop)).prodMk (hf.comp measurable_snd)

lemma played_meas (hf : Measurable f) (m : I) : Measurable (played f m) :=
  (clone_fun hf measurable_fst measurable_snd.fst (by fun_prop)).prodMk
    (clone_fun hf measurable_fst measurable_snd.fst measurable_snd.snd.snd)

theorem play_preserves (h : ProjectionEstimates f e X m) (g : Bool × Bool → ℝ) :
    (∫ x, g (played f m x)) = ∫ p, g (pair f p) := by
  have pq : MeasurePreserving (fun x : Sample => x.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  have mp := pq.comp (plan_mp h.sel.meas X m)
  have hm := (measurable_of_finite g).comp (pair_meas h.sel.meas)
  exact (integral_congr_ae ((play_eq h).mono fun _ e => congrArg g e)).trans
    ((integral_map mp.aemeasurable hm.aestronglyMeasurable).symm.trans
      (congrArg (fun μ => ∫ p, g (pair f p) ∂μ) mp.map_eq))

#print axioms play_preserves
end Colouring.Continuum.Terminal
