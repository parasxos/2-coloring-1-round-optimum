module

public import StrictTerminalAverage

@[expose] public section


/-! P09. First ordered limit. In an adjacent pair, the first rank
goes to one while the second rank remains fixed. -/

open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Terminal
variable {f : Rule} {e X m : I} {z : ℕ → I}

lemma left_limit (ha : Alternating f) (hz : ∀ n, z n < 1)
    (ht : Tendsto z atTop (𝓝 1)) {x b : I} (hb : b ≠ upperTrace f x) :
    ∀ᶠ n in atTop, f (x,b,z n) = if b < upperTrace f x then true else false := by
  rcases hb.lt_or_gt with hh|hh
  · rw [ite_eq_left hh]
    obtain ⟨y,hy⟩ := lt_iSup_iff.mp hh
    obtain ⟨hy',hy''⟩ := lt_iSup_iff.mp hy
    filter_upwards [ht.eventually (lt_mem_nhds hy')] with n hn
    exact bit_of_lt ha (hy''.trans_le (threshold_mono ha
      (show (x,y) ≤ (x,z n) from ⟨le_rfl,hn.le⟩)))
  rw [ite_eq_right hh.not_gt]
  refine Eventually.of_forall fun n => Bool.eq_false_iff.mpr fun he => hh.not_ge ?_
  exact (threshold_of_bit ha he).trans (threshold_le_upperTrace _ _ (hz n))

lemma center_limit (ha : Alternating f) (hz : ∀ n, z n < 1)
    (ht : Tendsto z atTop (𝓝 1)) (x y : I) :
    ∀ᶠ n in atTop, f (x,z n,y) = if threshold f (x,y) = 1 then true else false := by
  by_cases hh : threshold f (x,y) = 1
  · rw [ite_eq_left hh]
    exact Eventually.of_forall fun n => bit_of_lt ha ((hz n).trans_eq hh.symm)
  rw [ite_eq_right hh]
  filter_upwards [ht.eventually (lt_mem_nhds (lt_of_le_of_ne (threshold f (x,y)).2.2 hh))] with n hn
  exact Bool.eq_false_iff.mpr fun he => hn.not_ge (threshold_of_bit ha he)

def half (f : Rule) (m i : I) (p : T) : Bool :=
  if m < p.2.1 then
    if m < p.1 then
      if m < p.2.2 then true else if i < upperTrace (flipOuter f) p.2.2 then true else false
    else if m < p.2.2 then
      (if threshold f (p.1,i) = 1 then true else false)
    else f (p.1,i,p.2.2)
  else f (if m < p.1 then i else p.1,p.2.1,if m < p.2.2 then i else p.2.2)

lemma half_meas (hf : Measurable f) (ha : Alternating f) (m i : I) : Measurable (half f m i) := by
  have hm {u : T → I} (hu : Measurable u) : MeasurableSet {x | m < u x} :=
    measurableSet_lt (α:=I) measurable_const hu
  exact Measurable.ite (hm measurable_snd.fst)
    (Measurable.ite (hm measurable_fst)
      (Measurable.ite (hm measurable_snd.snd) measurable_const
        (Measurable.ite (measurableSet_lt (α:=I) measurable_const
          ((upperTrace_mono (flipOuter_alt ha)).measurable.comp measurable_snd.snd))
            measurable_const measurable_const))
      (Measurable.ite (hm measurable_snd.snd)
        (Measurable.ite (measurableSet_eq_fun
          ((threshold_meas hf).comp (measurable_fst.prodMk measurable_const))
          measurable_const) measurable_const measurable_const)
        (hf.comp (by fun_prop))))
    (hf.comp ((Measurable.ite (hm measurable_fst) measurable_const measurable_fst).prodMk
      (measurable_snd.fst.prodMk (Measurable.ite (hm measurable_snd.snd) measurable_const
        measurable_snd.snd))))

lemma graph_null {u : I → I} (hu : Measurable u) :
    ∀ᵐ p : I × I, p.2 ≠ u p.1 := by
  rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae (p:=fun p : I × I => p.2 ≠ u p.1)
    (measurableSet_eq_fun measurable_snd (hu.comp measurable_fst)).compl]
  exact Eventually.of_forall fun x => volume.ae_ne (u x)

lemma half_limit (h : ProjectionEstimates f e X m) {i : I} (hi : m < i)
    (hg : ∀ᵐ y, i ≠ upperTrace (flipOuter f) y)
    (hz : ∀ n, z n < 1) (ht : Tendsto z atTop (𝓝 1)) :
    Converges (fun n => clone f m i (z n)) (half f m i) := by
  have mp : MeasurePreserving (fun p : T => p.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  filter_upwards [mp.quasiMeasurePreserving.ae hg] with p hp
  rcases p with ⟨a,b,c⟩
  have hl := left_limit (flipOuter_alt h.sel.alt) hz ht (x:=c) hp
  have hc := center_limit h.sel.alt hz ht a i
  filter_upwards [ht.eventually (lt_mem_nhds h.high),hl,hc] with n hn hu hv
  change f (z n,i,c) = _ at hu
  have h₀ := h.full_bit (h.X_lt.trans hn) (hz n) hi
  by_cases ha : m < a <;> by_cases hb : m < b <;> by_cases hd : m < c <;>
    simp only [clone,half,ha,hb,hd,ite_true,ite_false,ite_eq_left (And.intro hi hn),h₀,hu,hv]

theorem half_min (h : ProjectionEstimates f e X m) :
    ∀ᵐ i, m < i → point (half f m i) = point f := by
  have mp : MeasurePreserving (Prod.swap : I × I → I × I) volume volume :=
    Measure.measurePreserving_swap
  have hg := mp.quasiMeasurePreserving.ae
    (graph_null (upperTrace_mono (flipOuter_alt h.sel.alt)).measurable)
  rw [Measure.volume_eq_prod] at hg
  filter_upwards [clone_min h,Measure.ae_ae_of_ae_prod hg] with i hp hi
  intro hh
  obtain ⟨z,hz,ht,h₀⟩ := Action.sample_high hp
  exact point_lim (fun _ => clone_meas h.sel.meas _ _ _)
    (half_meas h.sel.meas h.sel.alt _ _) (half_limit h hh hi hz ht)
    (Eventually.of_forall h₀)

#print axioms half_min
end Colouring.Continuum.Terminal
