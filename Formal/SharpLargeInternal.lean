module

public import SharpLargeAffine
public import LargeCut

@[expose] public section


/-! A12 §6. The one-coordinate move on the high input square.
The only limits needed are strict inequalities in sections of g. -/
open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip

variable {f g h : Rule} {e X s m l y z ξ i j r x x₀ : I} {p : Blocks}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Prefix f g h l p) (d : Active f g l) (hr : Zone g l r)

def upd (l r i x : I) := if x ∈ Y l r then i else x

def Inner (g : Rule) (l : I) (v : T) := v.1 ∈ J g l ∧ v.2.1 ∈ J g l ∧ v.2.2 ∈ domain g l

lemma target {v : T} (hr : v∈ringSet g r (σ l)) (hx : lowerCut g<v.1) :
    trial g h r (σ l) v = true ↔ ¬ (v.2.1 ∈ Y l r ∧ v.2.2 < r) := by
  rw [← not_iff_not,not_not]
  change trial g h r (σ l) v ≠ true ↔ _
  rw [trial_eq hr]
  refine ⟨fun h => ?_,fun h => .inl ⟨hr.1.1,h.1,hr.1.2.2.1,h.2⟩⟩
  rcases h with h|h
  · exact ⟨h.2.1,h.2.2.2⟩
  exact (hx.not_gt h.1.1.1.2).elim

lemma in_ring {v : T} (hv : Inner g l v) (hi : small g ≤ lowerCut g)
    (hy : v.1∈Y l r ∨ v.2.1∈Y l r ∨ v.2.2∈Y l r) :
    v ∈ ringSet g r (σ l) := by
  refine ⟨⟨⟨hi.trans_lt hv.1.1,hv.1.2⟩,⟨hi.trans_lt hv.2.1.1,hv.2.1.2⟩,hv.2.2⟩,?_⟩
  intro he
  exact hy.elim (fun h => h.1.not_gt he.1.2)
    (fun h => h.elim (fun h => h.1.not_gt he.2.1.2) (fun h => h.1.not_gt he.2.2.2))

lemma bits_same {v v' : T} (he : g v=h v') : bits g v = bits h v' := by
  by_cases hv : h v'=true
  · exact (Hessian.W_true (he.trans hv)).trans (Hessian.W_true hv).symm
  exact (Hessian.W_false (show g v≠true from fun h => hv (he.symm.trans h))).trans
    (Hessian.W_false hv).symm

include a b c d hr
lemma center_same (hi : i∈Y l r) :
    ∀ᵐ v:T, v.1∈J g l → v.2.1∈Y l r → v.2.2∈Y l r →
      g (v.1,i,v.2.2)=g v := by
  have hm : MeasurableSet {v:T | v.1∈J g l → v.2.1∈Y l r → v.2.2∈Y l r →
      g (v.1,i,v.2.2)=g v} := by
    simp only [imp_iff_not_or]
    exact (measurableSet_Ioo.preimage measurable_fst).compl.union
      ((measurableSet_Ioo.preimage measurable_snd.fst).compl.union
        ((measurableSet_Ioo.preimage measurable_snd.snd).compl.union
          (measurableSet_eq_fun (a.flat.meas.comp (measurable_fst.prodMk
            (measurable_const.prodMk measurable_snd.snd))) a.flat.meas)))
  rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae hm]
  filter_upwards [middle_all a b c d hr] with x hx
  by_cases hx' : x∈J g l
  · filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae (hx hx')] with v hv _ hy hz
    exact hv hz _ _ hi hy
  exact Eventually.of_forall fun _ h => (hx' h).elim

lemma last_guard : ∀ᵐ v:T, Inner g l v → v.2.2∈Y l r →
    g v≠true → height g l ≤ exc g v.1 ∧ exc g v.2.1 < height g l := by
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (safe_ae a b c d hr),
    measurePreserving_snd.quasiMeasurePreserving.ae (band_pin a b)] with v hv he hw hz hh
  exact ⟨le_of_not_gt fun h => hh (hv hw.1 h _ _ hw.2.1.2 hz),lt_of_not_ge fun h =>
    hh ((he ((d.high hr).trans hz.1) (d.ht.trans_le h)).2 _ hw.1.1)⟩

lemma prior_guard : ∀ᵐ v:T, Inner g l v → v.1∈Y l r →
    g v≠true → lowerCut g<v.2.2 → exc g v.2.1 < height g l := by
  filter_upwards [before_small a b c d hr] with v hv hw hx hh hz
  exact lt_of_not_ge fun h => hh (hv hx hw.2.1 h ⟨hz,hw.2.2.2⟩)

#print axioms center_same
#print axioms last_guard
end Colouring.Continuum.Large
