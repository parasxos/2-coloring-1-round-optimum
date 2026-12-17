module

public import SharpLargeOutside

@[expose] public section


/-! A12 §6. Limit identities for the actual measurable trial. -/
open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip

variable {f g h : Rule} {e X s m l y z ξ i j r x x₀ : I} {p : Blocks}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Prefix f g h l p) (d : Active f g l) (hr : Zone g l r)

include a b c d hr
lemma trial_outer : ∀ᵐ v:T, ¬Inner g l v → trial g h r (σ l) v=h v := by
  filter_upwards [trial_support a b c (d.high hr).le (σ l),skin a b c d hr,
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne r)] with v hv he hn hw
  by_contra hb
  obtain ⟨hx,hy,hz,hq⟩ := hv hb
  have ht := lt_of_le_of_ne (le_of_not_gt (fun hy' => hw ⟨hx,⟨hy',hy.2⟩,hz⟩)) he.yq
  have hm : v ∈ ringSet g r (σ l) := by
    by_contra hh
    exact hb (ite_eq_right hh)
  have hc := d.short_cut a hr
  have hi : v.1∈Y l r := ⟨lt_of_le_of_ne (le_of_not_gt fun hu =>
    hm.2 ⟨⟨hm.1.1.1,hu⟩,⟨hy.1,ht.trans hc⟩,hz.1,(hq ht).trans hc⟩) hn.symm,hx.2⟩
  exact hb (((target hm hx.1).mpr (fun h => (ht.trans hc).not_gt h.1.1)).trans
    (he.left hi ht hz.1).symm)

lemma external_step : ∀ᵐ i:I, i ∈ Y l r → ∀ᵐ v:T, ¬Inner g l v → Step g h l r i v := by
  filter_upwards [ae_slots (skin a b c d hr)] with i hi hi'
  filter_upwards [hi,skin a b c d hr,trial_outer a b c d hr,
    measurePreserving_fst.quasiMeasurePreserving.ae c.blocks.interior] with v hx hv ht hp hw
  unfold Step
  rw [bits_same (skin_first a d hr hv hw hi' hx.1),
    bits_same (skin_center a d hr hv hw hi' (fun h => (hp h).1) hx.2.1),
    bits_same (skin_last a d hr hv hw hi' hx.2.2)]
  exact Move.none (bits_same (ht hw))

theorem substitute {P:I→Prop} (hP:∀ᵐ i, P i) :
    ∃ ι:ℕ→I, (∀ n, P (ι n)) ∧ (∀ n, ι n∈Y l r) ∧ Tendsto ι atTop (𝓝 (σ l)) ∧
      ∀ᵐ v:T, ∀ᶠ n in atTop, Step g h l r (ι n) v := by
  obtain ⟨w,_,hw,ht⟩ := exists_seq_strictMono_tendsto' (d.stop hr)
  have he (n : ℕ) : volume (Ioo (w n) (σ l)) ≠ 0 := by
    rw [unitInterval.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hw n).2)).ne'
  choose ι hι h using (fun n => Measure.exists_mem_of_measure_ne_zero_of_ae (he n)
    (ae_restrict_of_ae (hP.and ((lawful a b c d hr).and (external_step a b c d hr)))))
  have hy (n) : ι n∈Y l r := ⟨(hw n).1.trans (hι n).1,(hι n).2⟩
  have hn : Tendsto ι atTop (𝓝 (σ l)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
      (fun n => (hι n).1.le) (fun n => (hι n).2.le)
  refine ⟨ι,fun n => (h n).1,hy,hn,?_⟩
  filter_upwards [internal a b c d hr hy hn (fun n => (h n).2.1),
    ae_all_iff.mpr (fun n => (h n).2.2 (hy n))] with v hv hv'
  by_cases hw : Inner g l v
  · exact hv hw
  exact Eventually.of_forall fun n => hv' n hw

#print axioms substitute
end Colouring.Continuum.Large
