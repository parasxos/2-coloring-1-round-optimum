module

public import Zero
public import SharpOrdered
public import TreeUpper

@[expose] public section


/-!
Z06, the upper axes. Use the ordered all-incoming trial at regular
pairs and bound the other axis by nonnegativity of its prices.
Take the two endpoints successively. Nullity of the top plateau is
used for the first limit only. Reversal gives the opposite inequality.
-/

open MeasureTheory Set Filter
open scoped unitInterval Topology

noncomputable section
namespace Colouring.Continuum

open Colouring.Tree
namespace TopAxis
variable {f : Rule}

def charge (f : Rule) (i : I) := ∫ z, Tree.incoming (event f) (z,i)

lemma compared (hf : Measurable f) {i j : I} (h : IncomingTest 1 f (i,j)) :
    charge (flipOuter f) j ≤ charge f i + Tree.incoming (event f) (i,j) := by
  let G := fun z => Tree.outgoing (event f) (j,z)
  let A := fun z => bits f (i,j,z)
  have he : (∫ z, A z) = Tree.outgoing (event f) (i,j) := by
    have hm : MeasurableSet {z | (i,j,z) ∈ event f} :=
      (event_meas hf).preimage (show Measurable fun z => (i,j,z) by fun_prop)
    exact integral_indicator_one hm
  have ha : Measurable A := (bits_meas hf).comp (show Measurable fun z => (i,j,z) by fun_prop)
  have hg : Measurable G :=
    ((outDeg_meas hf).subtype_val.comp (measurable_const.prodMk measurable_id))
  have ia := PairStep.price_int ha (fun _ => bits_bounds _ _)
  have ig := PairStep.price_int hg (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)
  have iag : Integrable (fun z => A z * G z) volume := PairStep.price_int (ha.mul hg) (fun z =>
    ⟨mul_nonneg (bits_bounds f _).1 measureReal_nonneg,
      (mul_le_of_le_one_left measureReal_nonneg (bits_bounds f _).2).trans measureReal_le_one⟩)
  have hw : (∫ z, A z - A z*G z) ≤ (∫ z, 1-G z) := by
    apply integral_mono (ia.sub iag) ((integrable_const 1).sub ig)
    intro z
    have h₁ : A z ≤ 1 := (bits_bounds f _).2
    have h₂ : G z ≤ 1 := measureReal_le_one
    change A z - A z * G z ≤ 1 - G z
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  rw [integral_sub ia iag,he,integral_sub (integrable_const 1) ig,integral_const,
    probReal_univ,one_smul] at hw
  have hp : 0 ≤ ∫ z, bits f (z,i,j) * Tree.incoming (event f) (z,i) :=
    integral_nonneg (fun _ => mul_nonneg (bits_bounds f _).1 measureReal_nonneg)
  have hn : 0 ≤ Tree.incoming (event f) (i,j) * Tree.outgoing (event f) (i,j) :=
    mul_nonneg measureReal_nonneg measureReal_nonneg
  change (∫ z, Tree.outgoing (event f) (j,z)) ≤ charge f i + Tree.incoming (event f) (i,j)
  unfold charge
  dsimp only [IncomingTest] at h
  unfold A G at hw
  linarith only [h,hw,hp,hn]

lemma lim_charge (hf : Measurable f) (ha : Alternating f)
    {t : ℕ → I} (hp : ∀ n, t n < 1) (ht : Tendsto t atTop (𝓝 1)) :
    Tendsto (fun n => charge f (t n)) atTop (𝓝 (1 - ∫ z, inverseTrace f z)) := by
  have hi := PairStep.price_int (inverse_mono f).measurable (fun _ =>
    ⟨measureReal_nonneg,measureReal_le_one⟩)
  have he : 1 - (∫ z, inverseTrace f z) = ∫ z, 1-inverseTrace f z := by
    rw [integral_sub (integrable_const 1) hi,integral_const,probReal_univ,one_smul]
  rw [he]
  unfold charge
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · exact fun n => ((incoming_meas (event_meas hf)).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards with z
    rw [Real.norm_eq_abs,Tree.incoming,abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  filter_upwards [Action.col_eq hf ha] with z hz
  rw [← hz]
  exact Action.high_degree hf ha hp ht z

lemma lim_n (hf : Measurable f) (ha : Alternating f)
    {t : ℕ → I} (_hp : ∀ n, t n < 1) (ht : Tendsto t atTop (𝓝 1))
    {j : I} (hj : ∀ᵐ z, threshold f (z,j) ≠ 1) :
    Tendsto (fun n => Tree.incoming (event f) (t n,j)) atTop (𝓝 0) := by
  have he n : Tree.incoming (event f) (t n,j) = ∫ z, bits f (z,t n,j) := by
    have hm : MeasurableSet {z | (z,t n,j) ∈ event f} :=
      (event_meas hf).preimage (show Measurable fun z => (z,t n,j) by fun_prop)
    exact (integral_indicator_one hm).symm
  simp_rw [he]
  rw [← integral_zero I ℝ]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · exact fun n => ((bits_meas hf).comp (show Measurable fun z => (z,t n,j) by fun_prop)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (bits_bounds _ _).1]
    exact (bits_bounds _ _).2
  filter_upwards [hj] with z hz
  have hl : threshold f (z,j) < 1 :=
    lt_of_le_of_ne (show threshold f (z,j) ≤ (1:I) from (threshold f (z,j)).2.2) hz
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [ht.eventually (lt_mem_nhds hl)] with n hn
  have h : (z,t n,j) ∉ event f := fun e => hn.not_ge (threshold_of_bit ha e)
  exact indicator_of_notMem h _

lemma axis (hf : Measurable f) (ha : Alternating f) (hm : Minimal 0 f)
    (h : ∀ᵐ p : I × I, threshold f p ≠ 1) :
    (∫ z, inverseTrace f z) ≤ ∫ z, inverseTrace (flipOuter f) z := by
  have ho : Optimal (2-2*1) f := by
    rw [mul_one,sub_self]
    exact fun _ hg => hm.1 _ hg.nullMeasurable
  have mp : MeasurePreserving (Prod.swap : I × I → I × I) volume volume :=
    Measure.measurePreserving_swap
  have he := mp.quasiMeasurePreserving.ae ((incoming_of_ordered hf ho).and h)
  rw [Measure.volume_eq_prod] at he
  have hi : ∀ᵐ j, charge (flipOuter f) j ≤ 1 - ∫ z, inverseTrace f z := by
    filter_upwards [Measure.ae_ae_of_ae_prod he] with j hj
    obtain ⟨t,hp,ht,ht'⟩ := Action.sample_high (hj.mono fun _ e => e.1)
    have h₁ := lim_charge hf ha hp ht
    have h₂ := lim_n hf ha hp ht (j := j) (hj.mono fun _ e => e.2)
    have hh := ge_of_tendsto (h₁.add h₂)
      (Eventually.of_forall (fun n => compared hf (i := t n) (j := j) (ht' n)))
    rwa [add_zero] at hh
  obtain ⟨t,hp,ht,ht'⟩ := Action.sample_high hi
  have hh := le_of_tendsto (lim_charge (flipOuter_meas hf) (flipOuter_alt ha) hp ht)
    (Eventually.of_forall ht')
  linarith only [hh]

end TopAxis

theorem Selected.top_axis {f : Rule} (a : Selected f)
    (h : volume {p | threshold f p = 1} = 0) :
    (∫ i, inverseTrace f i) = ∫ i, inverseTrace (flipOuter f) i := by
  have he : ∀ᵐ p : I × I, threshold f p ≠ 1 := by rw [ae_iff]; simpa using h
  have mp : MeasurePreserving (Prod.swap : I × I → I × I) volume volume :=
    Measure.measurePreserving_swap
  exact le_antisymm (TopAxis.axis a.meas a.alt a.min he)
    (TopAxis.axis (flipOuter_meas a.meas) (flipOuter_alt a.alt)
      (flipOuter_minimal a.meas a.min) (mp.quasiMeasurePreserving.ae he))

end Colouring.Continuum
#print axioms Colouring.Continuum.Selected.top_axis
