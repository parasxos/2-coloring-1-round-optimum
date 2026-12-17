module

public import SharpLargeStep

@[expose] public section


/-! A12 §6. The countable set of substituted ranks may share
one full-measure set of input triples. -/
open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip

variable {f g h : Rule} {e X s m l y z ξ i j r x x₀ : I} {p : Blocks}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Prefix f g h l p) (d : Active f g l) (hr : Zone g l r)

lemma ae_slots {P : T → Prop} (hp : ∀ᵐ v:T, P v) :
    ∀ᵐ i:I, ∀ᵐ v:T, P (i,v.2.1,v.2.2) ∧ P (v.1,i,v.2.2) ∧ P (v.1,v.2.1,i) := by
  have ha : MeasurePreserving (fun v:T => (v.2.1,v.1,v.2.2)) volume volume :=
    volume_preserving_prodAssoc.comp ((Measure.measurePreserving_swap.prod
      (MeasurePreserving.id volume)).comp volume_preserving_prodAssoc.symm)
  have hb : MeasurePreserving (fun v:T => (v.2.1,v.2.2,v.1)) volume volume :=
    volume_preserving_prodAssoc.comp Measure.measurePreserving_swap
  have hf : MeasurePreserving (fun v:T => (v.1,v.2.1)) volume volume :=
    measurePreserving_fst.comp volume_preserving_prodAssoc.symm
  have hm : MeasurePreserving (fun v:T => (v.1,v.2.2)) volume volume :=
    measurePreserving_snd.comp ha
  have hk := hp.and ((ha.quasiMeasurePreserving.ae hp).and (hb.quasiMeasurePreserving.ae hp))
  rw [Measure.volume_eq_prod] at hk
  filter_upwards [Measure.ae_ae_of_ae_prod hk] with i hi
  filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hi,
    hm.quasiMeasurePreserving.ae hi,hf.quasiMeasurePreserving.ae hi] with v hx hy hz
  exact ⟨hx.1,hy.2.1,hz.2.2⟩

def Lawful (g h : Rule) (l r i : I) := i ∈ Y l r →
  ∀ᵐ v:T, Inner g l v → Legal g h l r i v

include a b c d hr
lemma lawful : ∀ᵐ i:I, Lawful g h l r i := by
  filter_upwards [ae_slots ((wing_empty a b c d hr).and c.residual)] with i hi hi'
  filter_upwards [hi,center_same a b c d hr hi'] with v hv he hw
  have hl := hv.1.2 hi'.2 hw.2.1.2 hw.2.2.2
  have hm := hv.2.1.2 hw.1.2 hi'.2 hw.2.2.2
  refine ⟨he hw.1,?_,hl,hm,hv.2.2.2 hw.1.2 hw.2.1.2 hi'.2⟩
  intro hy hz
  exact ⟨fun h => hv.1.1 (d.inside a hr hi') hy hz (hl.trans h),
    fun h => hv.2.1.1 hw.1 hi' hz (hm.trans h)⟩

theorem internal {ι : ℕ → I} (hι : ∀ n, ι n ∈ Y l r)
    (ht : Tendsto ι atTop (𝓝 (σ l))) (hh : ∀ n, Lawful g h l r (ι n)) :
    ∀ᵐ v:T, Inner g l v → ∀ᶠ n in atTop, Step g h l r (ι n) v := by
  filter_upwards [regular a b c d hr,ae_all_iff.mpr (fun n => hh n (hι n))] with v hv he h
  obtain ⟨w,hw,hh⟩ := step_of_regular a b c d hr (hv h)
  filter_upwards [ht.eventually (lt_mem_nhds hw)] with n hn
  exact hh _ (hι n) hn (he n h)

#print axioms lawful
#print axioms internal
end Colouring.Continuum.Large
