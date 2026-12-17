module

public import Rearrange

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

def mean (f : Rule) : ℝ := volume.real {x | f x = true}
def ones (f : Rule) : Set (Fin 3 → I) := {x | f (x 0,x 1,x 2) = true}

lemma ones_meas {f : Rule} (hf : Measurable f) : MeasurableSet (ones f) :=
  measurableSet_eq_fun
    (hf.comp (show Measurable fun x : Fin 3 → I => (x 0,x 1,x 2) by fun_prop)) measurable_const

lemma triple_pres : MeasurePreserving (fun x : Fin 3 → I => (x 0,x 1,x 2)) volume volume :=
  ((MeasurePreserving.id (volume : Measure I)).prod (volume_preserving_piFinTwo (fun _ => I))).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => I) 0)

lemma mean_pi {f : Rule} (hf : Measurable f) : mean f = (volume (ones f)).toReal := by
  exact (triple_pres.measureReal_preimage
    (show MeasurableSet {x | f x = true} from measurableSet_eq_fun hf measurable_const).nullMeasurableSet).symm

lemma mean_eq {f : Rule} (hf : Measurable f) : mean (compress f) = mean f := by
  let u := first f
  let v := middle u
  let w := last v
  have hu : Measurable u := first_meas hf
  have hv : Measurable v := middle_meas hu
  have hw : Measurable w := last_meas hv
  change mean w = mean f
  rw [mean_pi hw, mean_pi hf]
  congr 1
  calc
    volume (ones w) = volume (ones v) := by
      rw [slice 2 (ones_meas hw), slice 2 (ones_meas hv)]
      apply lintegral_congr
      intro y
      exact fiber_hi (fun c => v (y 0,y 1,c))
        (hv.comp (show Measurable fun c : I => (y 0,y 1,c) by fun_prop)) true
    _ = volume (ones u) := by
      rw [slice 1 (ones_meas hv), slice 1 (ones_meas hu)]
      apply lintegral_congr
      intro y
      exact fiber_lo (fun b => u (y 0,b,y 1))
        (hu.comp (show Measurable fun b : I => (y 0,b,y 1) by fun_prop)) true
    _ = volume (ones f) := by
      rw [slice 0 (ones_meas hu), slice 0 (ones_meas hf)]
      apply lintegral_congr
      intro y
      exact fiber_hi (fun a => f (a,y 0,y 1))
        (hf.comp (show Measurable fun a : I => (a,y 0,y 1) by fun_prop)) true

lemma representative {f : Rule} (hf : NullMeasurable f (volume : Measure (I × I × I))) :
    ∃ g : Rule, Measurable g ∧ mean g = mean f ∧ agreement volume g = agreement volume f := by
  have h := hf.aemeasurable
  refine ⟨_, h.measurable_mk, ?_, (integral_congr_ae (edgeValue_congr_ae volume h.ae_eq_mk)).symm⟩
  apply measureReal_congr
  filter_upwards [h.ae_eq_mk] with x hx
  simp [hx]

theorem compression {f : Rule} (hf : NullMeasurable f (volume : Measure (I × I × I))) :
    ∃ g : Rule, Measurable g ∧ Alternating g ∧ mean g = mean f ∧
      agreement volume g ≤ agreement volume f := by
  obtain ⟨u,hu,hm,hp⟩ := representative hf
  exact ⟨compress u,last_meas (middle_meas (first_meas hu)),shape u,(mean_eq hu).trans hm,
    (improvement hu).trans_eq hp⟩

lemma window (i : Fin 4) :
    MeasurePreserving (fun x : Q =>
      (x (i.succAbove 0),x (i.succAbove 1),x (i.succAbove 2))) volume volume :=
  triple_pres.comp (measurePreserving_snd.comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => I) i))

def Converges (f : ℕ → Rule) (g : Rule) := ∀ᵐ x : I × I × I, ∀ᶠ n in atTop, f n x = g x

lemma agreement_lim {f : ℕ → Rule} {g : Rule} (hf : ∀ n, Measurable (f n)) (h : Converges f g) :
    Tendsto (fun n => agreement volume (f n)) atTop (𝓝 (agreement volume g)) := by
  unfold agreement
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const _) ?_ ?_
  · intro n
    apply Measurable.aestronglyMeasurable
    apply Measurable.ite _ measurable_const measurable_const
    exact measurableSet_eq_fun ((hf n).comp (by fun_prop)) ((hf n).comp (by fun_prop))
  · intro n
    filter_upwards with x
    unfold edgeValue
    split <;> norm_num
  · filter_upwards [(window 3).quasiMeasurePreserving.tendsto_ae.eventually h,
      (window 0).quasiMeasurePreserving.tendsto_ae.eventually h] with x hl hr
    apply tendsto_const_nhds.congr'
    filter_upwards [hl,hr] with n hn hm
    change f n (x 0,x 1,x 2) = g (x 0,x 1,x 2) at hn
    change f n (x 1,x 2,x 3) = g (x 1,x 2,x 3) at hm
    simp [edgeValue,hn,hm]

lemma mean_lim {f : ℕ → Rule} {g : Rule} (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (h : Converges f g) : Tendsto (fun n => mean (f n)) atTop (𝓝 (mean g)) := by
  have he {u : Rule} (hu : Measurable u) : mean u =
      ∫ x, (if u x = true then (1:ℝ) else 0) := by
    simpa [mean, Set.indicator] using (integral_indicator_one (μ := volume)
      (show MeasurableSet {x | u x = true} from measurableSet_eq_fun hu measurable_const)).symm
  simp_rw [fun n => he (hf n), he hg]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const _) ?_ ?_
  · intro n
    exact (Measurable.ite (measurableSet_eq_fun (hf n) measurable_const)
      measurable_const measurable_const).aestronglyMeasurable
  · intro n
    filter_upwards with x
    split <;> norm_num
  · filter_upwards [h] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hx] with n hn
    simp [hn]
