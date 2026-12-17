module

public import SharpProjectionCut
public import TreeTopAxis

@[expose] public section


/-! P04. Including equality in the top sign requires the endpoint
tie theorem. Both degree bounds must be strictly below one when the
test is met. -/

open MeasureTheory Set Filter
open scoped unitInterval Topology

noncomputable section
namespace Colouring.Continuum

variable {f : Rule}

lemma in_high_limit (hf : Measurable f) (ha : Alternating f) :
    ∀ᵐ x, ∀ t : ℕ → I, (∀ n, t n < 1) → Tendsto t atTop (𝓝 1) →
      Tendsto (fun n => (inDeg f (x,t n):ℝ)) atTop (𝓝 (1-inverseTrace f x)) := by
  filter_upwards [Action.col_eq hf ha] with x hx
  intro t hp ht
  rw [← hx]
  exact Action.high_degree hf ha hp ht x

theorem plateau_sign (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    (hL : upperCut f < 1) (hM : upperCut (flipOuter f) < 1) :
    ∀ᵐ p : I × I, threshold f p = 1 ↔
      1 ≤ inverseTrace f p.1 + inverseTrace (flipOuter f) p.2 := by
  have mp : MeasurePreserving (fun p : (I × I) × I => (p.1.1,p.2,p.1.2)) volume volume :=
    ((MeasurePreserving.id volume).prod Measure.measurePreserving_swap).comp volume_preserving_prodAssoc
  have hr : ∀ᵐ p : T, f p = true ↔ incident f p < 1 := by
    simpa only [zero_div,sub_zero] using strict_response hf h
  have hp := mp.quasiMeasurePreserving.ae (hr.and (endpoint_ties hf ha (minimal_best hf h)))
  rw [Measure.volume_eq_prod] at hp
  have hx : MeasurePreserving (Prod.fst : I × I → I) volume volume := measurePreserving_fst
  have hy : MeasurePreserving (Prod.snd : I × I → I) volume volume := measurePreserving_snd
  have e := (in_high_limit hf ha).and ((inverseD_ae ha).and (volume.ae_ne (1:I)))
  have g := ((in_high_limit (flipOuter_meas hf) (flipOuter_alt ha))).and
    ((inverseD_ae (flipOuter_alt ha)).and (volume.ae_ne (1:I)))
  filter_upwards [Measure.ae_ae_of_ae_prod hp,hx.quasiMeasurePreserving.ae e,
    hy.quasiMeasurePreserving.ae g] with p h₀ h₁ h₂
  have l : inverseTrace f p.1 < 1 :=
    (le_upper_cut (lt_of_le_of_ne p.1.2.2 h₁.2.2)).trans_lt hL
  have r : inverseTrace (flipOuter f) p.2 < 1 :=
    (le_upper_cut (lt_of_le_of_ne p.2.2.2 h₂.2.2)).trans_lt hM
  constructor
  · intro hm
    obtain ⟨t,ht,hu,hv⟩ := Action.sample_high h₀
    have e : Tendsto (fun n => incident f (p.1,t n,p.2)) atTop
        (𝓝 ((1-inverseTrace f p.1)+(1-inverseTrace (flipOuter f) p.2))) :=
      (h₁.1 t ht hu).add (h₂.1 t ht hu)
    have h' := le_of_tendsto e (Eventually.of_forall fun n =>
      ((hv n).1.mp (bit_of_lt ha ((ht n).trans_eq hm.symm))).le)
    linarith only [h']
  · intro hv
    have he : ∀ᵐ z : I, f (p.1,z,p.2) = true := by
      filter_upwards [h₀,volume.ae_ne (1:I)] with z hz hn
      have hu : z < 1 := lt_of_le_of_ne z.2.2 hn
      have e : (inDeg f (p.1,z):ℝ) ≤ 1 - inverseTrace f p.1 :=
        (upper_inverse hf ha _ hu).trans_eq (congrArg (1-·) h₁.2.1)
      have g : (outDeg f (z,p.2):ℝ) ≤ 1 - inverseTrace (flipOuter f) p.2 :=
        (upper_inverse (flipOuter_meas hf) (flipOuter_alt ha) _ hu).trans_eq (congrArg (1-·) h₂.2.1)
      have hb : incident f (p.1,z,p.2) ≤ 1 := by
        change (inDeg f (p.1,z):ℝ) + outDeg f (z,p.2) ≤ 1
        linarith only [hv,e,g]
      apply hz.1.mpr
      refine lt_of_le_of_ne hb ?_
      intro h'
      rcases hz.2 h' with ⟨hm,_⟩|⟨_,hm⟩
      · change (inDeg f (p.1,z):ℝ) = 1 at hm
        linarith only [hm,e,hv,r]
      · change (outDeg f (z,p.2):ℝ) = 1 at hm
        linarith only [hm,g,hv,l]
    apply Subtype.ext
    have eq : {z | f (p.1,z,p.2) = true} =ᵐ[volume] univ :=
      he.mono (fun _ hz => iff_of_true hz (mem_univ _))
    change volume.real {z | f (p.1,z,p.2) = true} = 1
    rw [measureReal_congr eq,probReal_univ]

#print axioms plateau_sign
end Colouring.Continuum
