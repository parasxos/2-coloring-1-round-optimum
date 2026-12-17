module

public import StrictEqualArea
public import DeleteSetup

@[expose] public section


/-!
E01. Adjacent ones in the separated low-high-high-low pattern fit
inside the product of two upper-trace strips. The product estimate
holds for every cut and does not require optimality.
-/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Removal

variable {f : Rule}

def traceStrip (f : Rule) (s : I) := {p : I × I | p.1 ≤ s ∧ s < p.2 ∧ p.2 ≤ upperTrace f p.1}

lemma strip_meas (ha : Alternating f) (s : I) : MeasurableSet (traceStrip f s) :=
  (measurableSet_le measurable_fst measurable_const).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le (f:=fun p : I × I => p.2) (g:=fun p => upperTrace f p.1) measurable_snd ((upperTrace_mono ha).measurable.comp measurable_fst)))

lemma strip_area (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    volume.real (traceStrip f (lowerCut f)) = area f := by
  let c := lowerCut f
  let g := (traceStrip f c).indicator (1 : I × I → ℝ)
  have ig : Integrable g volume := (integrable_const 1).indicator (strip_meas ha _)
  rw [← integral_indicator_one (strip_meas ha _),Measure.volume_eq_prod,integral_prod g ig,
    area,← integral_indicator measurableSet_Iio]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (0:I),volume.ae_ne c,ZPlateau.width_trace hf ha h] with x hx hc he
  rcases hc.lt_or_gt with e|e
  · have eq : (fun y => g (x,y)) = (Ioc c (upperTrace f x)).indicator (1:I → ℝ) := by
      funext y
      simp [g,traceStrip,indicator,e.le]
    rw [eq,integral_indicator_one measurableSet_Ioc,
      Tree.len (lowerCut_le_upperTrace f (lt_of_le_of_ne x.2.1 hx.symm)),
      indicator_of_mem (show x ∈ Iio (lowerCut f) from e),he e]
    rfl
  · rw [indicator_of_notMem (show x ∉ Iio (lowerCut f) from e.not_gt)]
    exact integral_eq_zero_of_ae (Eventually.of_forall fun _ =>
      indicator_of_notMem (show (x,_) ∉ traceStrip f c from fun m => e.not_ge m.1) _)

lemma P₂_product (ha : Alternating f) (s : I) :
    P₂ f s ≤ volume.real (traceStrip f s)*volume.real (traceStrip (flipOuter f) s) := by
  let v (p : Tree.Quad) := ((p.1,p.2.1),(p.2.2.2,p.2.2.1))
  have a : MeasurePreserving (fun p : Tree.Quad => ((p.1,p.2.1),p.2.2)) volume volume :=
    MeasurePreserving.symm MeasurableEquiv.prodAssoc volume_preserving_prodAssoc
  have b : MeasurePreserving v volume volume :=
    ((MeasurePreserving.id volume).prod Measure.measurePreserving_swap).comp a
  have he : MeasurableSet (traceStrip f s ×ˢ traceStrip (flipOuter f) s) :=
    (strip_meas ha s).prod (strip_meas (flipOuter_alt ha) s)
  rw [← Tree.vprod,← b.measureReal_preimage he.nullMeasurableSet]
  have hi : MeasurePreserving (fun p : Tree.Quad => p.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  have hj : MeasurePreserving (fun p : Tree.Quad => p.2.2.1) volume volume :=
    measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_snd)
  rw [P₂,measureReal_def,measureReal_def]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hi.quasiMeasurePreserving.ae (volume.ae_ne (1:I)),
    hj.quasiMeasurePreserving.ae (volume.ae_ne (1:I))] with p ni nj
  intro hp
  rcases p with ⟨x,i,j,y⟩
  have ei : i < 1 := lt_of_le_of_ne i.2.2 ni
  have ej : j < 1 := lt_of_le_of_ne j.2.2 nj
  have u : i ≤ upperTrace f x := (threshold_of_bit ha
    (show f (x,i,j) = true from hp.1.1)).trans (threshold_le_upperTrace _ _ ej)
  have w : j ≤ upperTrace (flipOuter f) y := (threshold_of_bit (flipOuter_alt ha)
    (show flipOuter f (y,j,i) = true from hp.1.2)).trans (threshold_le_upperTrace _ _ ei)
  exact ⟨⟨hp.2.1,hp.2.2.1,u⟩,hp.2.2.2.2,hp.2.2.2.1,w⟩

theorem P₂_bound (h : Selected f) (ht : ZPlateau.t f = ZPlateau.q f) :
    P₂ f (lowerCut f) ≤ area f * area (flipOuter f) := by
  have hm := strip_area (flipOuter_meas h.meas) (flipOuter_alt h.alt)
    (flipOuter_minimal h.meas h.min)
  rw [show lowerCut (flipOuter f) = lowerCut f from Subtype.ext ht] at hm
  rw [← strip_area h.meas h.alt h.min,← hm]
  exact P₂_product h.alt _

#print axioms P₂_bound
end Colouring.Continuum.Removal
