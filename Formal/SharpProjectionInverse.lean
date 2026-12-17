module

public import SharpProjectionCut
public import TreeTopAxis

@[expose] public section


/-! P04. The last label limit may have zero outgoing length even
though no ordinary rank realizes that endpoint. Take the limit of
the strict response on a regular row. -/

open MeasureTheory Set Filter
open scoped unitInterval Topology

noncomputable section
namespace Colouring.Continuum

variable {f : Rule}

lemma noPlateau_limit (hf : Measurable f) (ha : Alternating f)
    {t : ℕ → I} (hp : ∀ n, t n < 1) (ht : Tendsto t atTop (𝓝 1))
    {x : I} (hx : noPlateau f x) :
    Tendsto (fun n => (outDeg f (x,t n):ℝ)) atTop (𝓝 0) := by
  apply TopAxis.lim_n (flipOuter_meas hf) (flipOuter_alt ha) hp ht (j:=x)
  filter_upwards [volume.ae_ne (1:I)] with z hz
  exact (hx z (lt_of_le_of_ne z.2.2 hz)).ne

theorem plateau_inverse (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    ∀ᵐ x, noPlateau f x → inverseTrace f x = lowerTrace f x := by
  have mp : MeasurePreserving (Prod.swap : I × I → I × I) volume volume :=
    Measure.measurePreserving_swap
  have he := mp.quasiMeasurePreserving.ae ((after_response h hf).and (full_implies_zero hf h))
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he,inverseD_ae ha] with x hx h'
  intro hn
  rw [← h',← inBand_one ha]
  apply measureReal_congr
  filter_upwards [hx] with y hy
  refine ⟨fun hd => ?_,hy.2.1⟩
  have h₀ : ∀ᵐ z : I, f (y,x,z) = false := mass_zero_ae hd
  obtain ⟨t,hp,ht,hr⟩ := Action.sample_high (hy.1.and h₀)
  have he : ∀ n, 1 ≤ (inDeg f (y,x):ℝ)+outDeg f (x,t n) := by
    intro n
    exact le_of_not_gt (fun e => Bool.false_ne_true ((hr n).2.symm.trans ((hr n).1.mpr e)))
  have ht' := tendsto_const_nhds (x:=(inDeg f (y,x):ℝ)) |>.add (noPlateau_limit hf ha hp ht hn)
  have h₁ := ge_of_tendsto ht' (Eventually.of_forall he)
  exact le_antisymm (inDeg f (y,x)).2.2 (by simpa using h₁)

#print axioms plateau_inverse
end Colouring.Continuum
