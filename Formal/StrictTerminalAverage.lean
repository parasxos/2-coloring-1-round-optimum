module

public import StrictTerminalPair

@[expose] public section


/-! P09. An average of feasible rules attaining the lexicographic
minimum is concentrated on rules at that minimum. -/

open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Terminal
variable {f : Rule} {e X m : I}

private lemma attained {g : I × I → ℝ} {a : ℝ} (hi : Integrable g volume)
    (he : (∫ x, g x) = a) (hl : ∀ᵐ x, a ≤ g x) : ∀ᵐ x, g x = a := by
  have hn : 0 ≤ᵐ[volume] fun x => g x - a := hl.mono fun _ hx => sub_nonneg.mpr hx
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn (hi.sub (integrable_const a))).mp
    (by rw [integral_sub hi (integrable_const a),he]; simp)
  exact hz.mono fun _ hx => sub_eq_zero.mp hx

private theorem average (h : ProjectionEstimates f e X m)
    {G : Rule → ℝ} (g : Bool × Bool → ℝ) (hb : ∀ x, ‖g x‖ ≤ 1)
    (he : ∀ u : Rule, Measurable u → G u = ∫ q, g (pair u q))
    (hl : ∀ᵐ z : I × I, G f ≤ G (clone f m z.1 z.2)) :
    ∀ᵐ z : I × I, G (clone f m z.1 z.2) = G f := by
  let k := fun z : (I × I) × Tree.Quad => g (pair (clone f m z.1.1 z.1.2) z.2)
  have mp : MeasurePreserving (fun z : (I × I) × Tree.Quad => (z.1.1,z.1.2,z.2)) volume volume :=
    volume_preserving_prodAssoc
  have hm := (measurable_of_finite g).comp (played_meas h.sel.meas m)
  have hi : Integrable k (volume.prod volume) := Integrable.of_bound
    (hm.comp mp.measurable).aestronglyMeasurable 1 (Eventually.of_forall fun _ => hb _)
  have ex (z : I × I) : G (clone f m z.1 z.2) = ∫ q, k (z,q) :=
    he _ (clone_meas h.sel.meas _ _ _)
  simp_rw [ex] at hl ⊢
  apply attained hi.integral_prod_left _ hl
  rw [← integral_prod _ hi,he f h.sel.meas,← play_preserves h g]
  exact (integral_map mp.aemeasurable hm.aestronglyMeasurable).symm.trans
    (by rw [mp.map_eq]; rfl)

theorem clone_min (h : ProjectionEstimates f e X m) :
    ∀ᵐ i, ∀ᵐ j, point (clone f m i j) = point f := by
  obtain ⟨hl,hh⟩ := h.sel.min
  simp only [point,tilt,zero_mul,add_zero] at hl hh
  have ha : ∀ᵐ z : I × I, agreement volume (clone f m z.1 z.2) = agreement volume f := by
    refine average h (G:=agreement volume) (fun x => if x.1 = x.2 then 1 else 0)
      (by intros; split <;> norm_num) ?_
      (Eventually.of_forall fun z => hl _ (clone_meas h.sel.meas _ _ _).nullMeasurable)
    intro u hu
    have hm := (measurable_of_finite (fun x : Bool × Bool => if x.1 = x.2 then (1:ℝ) else 0)).comp
      (pair_meas hu)
    exact (integral_map Tree.order4_pres.aemeasurable hm.aestronglyMeasurable).symm.trans
      (by rw [Tree.order4_pres.map_eq]; rfl)
  have hb : ∀ᵐ z : I × I, mean (clone f m z.1 z.2) = mean f := by
    refine average h (G:=mean) (fun x => bit x.2)
      (by intro; unfold bit; split <;> norm_num) ?_
      (ha.mono fun z hz => hh _ (clone_meas h.sel.meas _ _ _).nullMeasurable hz)
    intro u hu
    have hp : MeasurePreserving (Prod.snd : Tree.Quad → T) volume volume :=
      measurePreserving_snd
    have eh : (∫ x, bit (u x)) = mean u := by
      simpa [mean,bit,Set.indicator] using (integral_indicator_one (μ:=volume)
        (show MeasurableSet {x | u x = true} from measurableSet_eq_fun hu measurable_const))
    rw [← eh,← hp.map_eq]
    exact integral_map hp.aemeasurable ((measurable_of_finite bit).comp hu).aestronglyMeasurable
  have hp := ha.and hb
  rw [Measure.volume_eq_prod] at hp
  exact (Measure.ae_ae_of_ae_prod hp).mono fun _ e => e.mono fun _ a => Prod.ext a.1 a.2

theorem point_lim {g : ℕ → Rule} {u : Rule} (hg : ∀ n, Measurable (g n))
    (hu : Measurable u) (h : Converges g u) (hp : ∀ᶠ n in atTop, point (g n) = point f) :
    point u = point f :=
  tendsto_nhds_unique_of_eventuallyEq ((agreement_lim hg h).prodMk_nhds (mean_lim hg hu h))
    tendsto_const_nhds hp

#print axioms clone_min
end Colouring.Continuum.Terminal
