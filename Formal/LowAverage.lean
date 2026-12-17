module

public import LowPair
public import StrictTerminalAverage

@[expose] public section


/-! P12. The pair law of the unmodified rule is the average of
the laws after concentrating the initial ranks at a single label. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.FlatLow
open Terminal
variable {f : Rule} {s : I}

def mixed (f : Rule) (s : I) (x : Sample) := pair (test f s x.1) x.2.2

lemma mixed_meas (hf : Measurable f) (s : I) : Measurable (mixed f s) :=
  (test_fun hf measurable_fst (by fun_prop)).prodMk
    (test_fun hf measurable_fst measurable_snd.snd.snd)

theorem mix_eq (h : FlatLow f s) (ht : lowerCut (flipOuter f) ≤ lowerCut f) :
    ∀ᵐ x : Sample, mixed f s x = pair f (route (choose (lowerCut f) s) x).2.2 := by
  have pq : MeasurePreserving (fun x : Sample => x.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  have pi : MeasurePreserving (fun x : Sample => x.1) volume volume := measurePreserving_fst
  have pa := measurePreserving_fst.comp pq
  have pb := measurePreserving_fst.comp (measurePreserving_snd.comp pq)
  have pc := measurePreserving_fst.comp (measurePreserving_snd.comp (measurePreserving_snd.comp pq))
  have pd := measurePreserving_snd.comp (measurePreserving_snd.comp (measurePreserving_snd.comp pq))
  have hp : ∀ᵐ i : I, 0 < i := (volume.ae_ne (0:I)).mono fun i hi => lt_of_le_of_ne i.2.1 hi.symm
  have he : ∀ᵐ i : I, i < 1 := (volume.ae_ne (1:I)).mono fun i hi => lt_of_le_of_ne i.2.2 hi
  have hx := hp.and (volume.ae_ne (lowerCut (flipOuter f)))
  have hy := hp.and (volume.ae_ne (lowerCut f))
  filter_upwards [pi.quasiMeasurePreserving.ae hp,pa.quasiMeasurePreserving.ae hx,
    pb.quasiMeasurePreserving.ae (hx.and he),pc.quasiMeasurePreserving.ae hy,
    pd.quasiMeasurePreserving.ae hy] with x hi ha hb hc hd
  exact h.pair_at hi ha.1 hb.1.1 hc.1 hd.1 hb.1.2 ha.2 hc.2 hd.2 ht hb.2

theorem mix_preserves (h : FlatLow f s) (ht : lowerCut (flipOuter f) ≤ lowerCut f)
    (g : Bool × Bool → ℝ) :
    (∫ x, g (mixed f s x)) = ∫ p, g (pair f p) := by
  have pq : MeasurePreserving (fun x : Sample => x.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  have mp := pq.comp (chosen (lowerCut f) s)
  have hm := (measurable_of_finite g).comp (pair_meas h.meas)
  exact (integral_congr_ae ((h.mix_eq ht).mono fun _ e => congrArg g e)).trans
    ((integral_map mp.aemeasurable hm.aestronglyMeasurable).symm.trans
      (congrArg (fun μ => ∫ p, g (pair f p) ∂μ) mp.map_eq))

private lemma attained {g : I × I → ℝ} {a : ℝ} (hi : Integrable g volume)
    (he : (∫ x, g x) = a) (hl : ∀ᵐ x, a ≤ g x) : ∀ᵐ x, g x = a := by
  have hn : 0 ≤ᵐ[volume] fun x => g x - a := hl.mono fun _ hx => sub_nonneg.mpr hx
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn (hi.sub (integrable_const a))).mp
    (by rw [integral_sub hi (integrable_const a),he]; simp)
  exact hz.mono fun _ hx => sub_eq_zero.mp hx

private theorem average (h : FlatLow f s) (ht : lowerCut (flipOuter f) ≤ lowerCut f)
    {G : Rule → ℝ} (g : Bool × Bool → ℝ) (hb : ∀ x, ‖g x‖ ≤ 1)
    (he : ∀ u : Rule, Measurable u → G u = ∫ q, g (pair u q))
    (hl : ∀ᵐ z : I × I, G f ≤ G (test f s z.1)) :
    ∀ᵐ z : I × I, G (test f s z.1) = G f := by
  let k := fun z : (I × I) × Tree.Quad => g (pair (test f s z.1.1) z.2)
  have mp : MeasurePreserving (fun z : (I × I) × Tree.Quad => (z.1.1,z.1.2,z.2)) volume volume :=
    volume_preserving_prodAssoc
  have hm := (measurable_of_finite g).comp (mixed_meas h.meas s)
  have hi : Integrable k (volume.prod volume) := Integrable.of_bound
    (hm.comp mp.measurable).aestronglyMeasurable 1 (Eventually.of_forall fun _ => hb _)
  have ex (z : I × I) : G (test f s z.1) = ∫ q, k (z,q) :=
    he _ (test_meas h.meas _ _)
  simp_rw [ex] at hl ⊢
  apply attained hi.integral_prod_left _ hl
  rw [← integral_prod _ hi,he f h.meas,← mix_preserves h ht g]
  exact (integral_map mp.aemeasurable hm.aestronglyMeasurable).symm.trans
    (by rw [mp.map_eq]; rfl)

theorem test_min (h : FlatLow f s) (ht : lowerCut (flipOuter f) ≤ lowerCut f) :
    ∀ᵐ i, point (test f s i) = point f := by
  obtain ⟨hl,hh⟩ := h.opt
  simp only [point,tilt,zero_mul,add_zero] at hl hh
  have ha : ∀ᵐ z : I × I, agreement volume (test f s z.1) = agreement volume f := by
    refine average h ht (G:=agreement volume) (fun x => if x.1 = x.2 then 1 else 0)
      (by intros; split <;> norm_num) ?_
      (Eventually.of_forall fun z => hl _ (test_meas h.meas _ _).nullMeasurable)
    intro u hu
    have hm := (measurable_of_finite (fun x : Bool × Bool => if x.1 = x.2 then (1:ℝ) else 0)).comp
      (pair_meas hu)
    exact (integral_map Tree.order4_pres.aemeasurable hm.aestronglyMeasurable).symm.trans
      (by rw [Tree.order4_pres.map_eq]; rfl)
  have hb : ∀ᵐ z : I × I, mean (test f s z.1) = mean f := by
    refine average h ht (G:=mean) (fun x => bit x.2)
      (by intro; unfold bit; split <;> norm_num) ?_
      (ha.mono fun z hz => hh _ (test_meas h.meas _ _).nullMeasurable hz)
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
  exact (Measure.ae_ae_of_ae_prod hp).mono fun _ e => by
    obtain ⟨_,a⟩ := e.exists
    exact Prod.ext a.1 a.2

#print axioms test_min
end Colouring.Continuum.FlatLow
