module

public import SharpLargePair

@[expose] public section


/-! A12 §5. The intermediate wing is empty on Y. Its adjacent
face on the original band is then full. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip
open Hessian (N)
open OneFlat (Cell)

variable {f g h : Rule} {e X s m l y z ξ i j r x x₀ : I} {p : Blocks}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Prefix f g h l p) (d : Active f g l) (hr : Zone g l r)

include a b c d hr
lemma wing_empty : ∀ᵐ v : T, v.1 ∈ J g l → v.2.1∈Y l r →
    v.2.2∈Strip.band g → h v ≠ true := by
  have hn : ∀ᵐ v:Pair, v.1 ∈ J g l → v.2 ∈ Y l r → 1-q g-c₀ f g l ≤ N h v.1 v.2 := by
    have mp : MeasurePreserving (Prod.swap:Pair→Pair) volume volume := Measure.measurePreserving_swap
    have hw : MeasurableSet {v:Pair | v.2 ∈ J g l → v.1 ∈ Y l r → 1-q g-c₀ f g l ≤ N h v.2 v.1} := by
      simp only [imp_iff_not_or]
      exact (measurableSet_Ioo.preimage measurable_snd).compl.union
        ((measurableSet_Ioo.preimage measurable_fst).compl.union
          (measurableSet_le measurable_const ((inDeg_meas c.meas).subtype_val.comp measurable_swap)))
    apply mp.quasiMeasurePreserving.ae (p:=fun v => v.2 ∈ J g l → v.1 ∈ Y l r →
      1-q g-c₀ f g l ≤ N h v.2 v.1)
    rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae hw]
    filter_upwards [coverage a b c d hr] with i hi
    by_cases he : i∈Y l r
    · filter_upwards [hi he] with x hx h _
      exact hx h.1 h.2
    exact Eventually.of_forall fun _ _ h => (he h).elim
  have mp : MeasurePreserving (fun z:T => (z.1,z.2.1)) volume volume :=
    measurePreserving_fst.comp volume_preserving_prodAssoc.symm
  filter_upwards [mp.quasiMeasurePreserving.ae hn,
    measurePreserving_snd.quasiMeasurePreserving.ae (c.high_cap a),
    weak_bit c.meas c.opt] with v hn hd hw hx hi hξ he
  have h₁ := hn hx hi
  have hu : 1-q g < (v.2.1:ℝ) :=
    (sub_le_sub_left (show t g≤q g from a.term.sel.orient) 1).trans_lt ((d.high hr).trans hi.1)
  have h₂ : 1-q g ≤ Hessian.D h v.2.1 v.2.2 := hd hu hξ.1 hξ.2
  have h₃ : N h v.1 v.2.1 + Hessian.D h v.2.1 v.2.2 ≤ 1 := hw.1 he
  have h₄ := d.cost
  unfold u gap at h₄
  linarith only [h₁,h₂,h₃,h₄]

lemma wing_cap :
    ∀ᵐ v : Pair, v.1 ∈ Y l r → v.2 ∈ Strip.band g → N h v.1 v.2 ≤ (l:ℝ) := by
  have hl := c.lower_pin a
  rw [OneFlat.end_cut a b] at hl
  filter_upwards [ae_before (hl.and (wing_empty a b c d hr))] with v hv hi hξ
  have hs : {x : I | h (x,v.1,v.2)=true} ≤ᵐ[volume] Ici (σ l) := by
    filter_upwards [hv,volume.ae_ne (lowerCut g)] with x hx hq he
    change σ l ≤ x
    apply le_of_not_gt
    intro hw
    rcases lt_or_gt_of_ne hq with h'|h'
    · exact hx.1 h' ((d.high hr).trans hi.1) he
    exact hx.2 ⟨h',hw⟩ hi hξ he
  have he := len_ae hs
  rw [measureReal_def volume (Ici (σ l)),unitInterval.volume_Ici,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (σ l).2.2)] at he
  exact he.trans_eq (show 1-(1-(l:ℝ)) = _ from sub_sub_cancel _ _)

lemma cross :
    ∀ᵐ v:T, v.1 ∈ Y l r → v.2.1 ∈ Strip.band g →
      small g < v.2.2 → h v=true := by
  have mp : MeasurePreserving (fun z:T => (z.1,z.2.1)) volume volume :=
    measurePreserving_fst.comp volume_preserving_prodAssoc.symm
  have hl : (l:ℝ)<t g := unitInterval.symm_lt_symm.mp d.room
  have ho := c.out_flat a
  rw [OneFlat.end_cut a b] at ho
  filter_upwards [mp.quasiMeasurePreserving.ae (wing_cap a b c d hr),
    measurePreserving_snd.quasiMeasurePreserving.ae ho,
    weak_bit c.meas c.opt] with v hn hd hw hi hξ hz
  by_contra hb
  have h₁ : N h v.1 v.2.1 ≤ (l:ℝ) := hn hi hξ
  have h₂ : Hessian.D h v.2.1 v.2.2 ≤ 1-t g := hd hz
  have h₃ : 1 ≤ N h v.1 v.2.1 + Hessian.D h v.2.1 v.2.2 := hw.2 hb
  linarith only [h₁,h₂,h₃,hl]

#print axioms wing_empty
#print axioms cross
end Colouring.Continuum.Large
