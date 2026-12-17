module

public import StrictCrossReset

@[expose] public section


/-! R07. The entry and exit decisions are fixed if the start of the strip precedes t. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.CrossStrip
open ZPlateau Hessian Strip Large OneFlat ResetData
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (c : Prefix f g h l p)


variable {β:I} (ha : area f=0) (d : Wide g h l β)
include a c ha d
theorem wing_empty :
    ∀ᵐ v : T, v.1 ∈ Ioo (lowerCut g) (σ l) → v.2.1 ∈ Ioo (σ β) (σ l) →
      lowerCut (flipOuter g) < v.2.2 → v.2.2 < lowerCut g → h v ≠ true := by
  have mp : MeasurePreserving (fun z:T => (z.1,z.2.1)) volume volume :=
    measurePreserving_fst.comp volume_preserving_prodAssoc.symm
  have hq : q g < 0.476 := a.q_eq.trans_lt a.trim.2.1
  have hl : β < lowerCut g := d.low
  have hu : 1-q g < (σ β:ℝ) := unitInterval.symm_lt_symm.mpr hl
  filter_upwards [mp.quasiMeasurePreserving.ae (price a c ha d),
    measurePreserving_snd.quasiMeasurePreserving.ae (c.high_cap a),
    weak_response c.meas c.opt] with v hn hd hw hx hi hξ hξ' he
  have h₁ : 1-q g ≤ N h v.1 v.2.1 := (hn hx hi).ge
  have h₂ : 1-q g ≤ D h v.2.1 v.2.2 := hd (hu.trans hi.1) hξ hξ'
  have h₃ : N h v.1 v.2.1 + D h v.2.1 v.2.2 ≤ 1-0/2 := hw.1 he
  linarith only [h₁,h₂,h₃,hq]

theorem wing_cap :
    ∀ᵐ r : Pair, r.1 ∈ Ioo (σ β) (σ l) → lowerCut (flipOuter g) < r.2 → r.2 < lowerCut g →
      N h r.1 r.2 ≤ (l:ℝ) := by
  have hm : MeasurePreserving (Prod.swap : Pair × I → T) volume volume :=
    Measure.measurePreserving_swap
  have hh := hm.quasiMeasurePreserving.ae ((low_stop a c ha).and (wing_empty a c ha d))
  rw [Measure.volume_eq_prod] at hh
  filter_upwards [Measure.ae_ae_of_ae_prod hh] with r hr hi hξ hξ'
  have hs : {x : I | h (x,r.1,r.2) = true} ≤ᵐ[volume] Ici (σ l) := by
    filter_upwards [hr,volume.ae_ne (lowerCut g)] with x hx hq he
    change σ l ≤ x
    apply le_of_not_gt
    intro hl
    rcases lt_or_gt_of_ne hq with h'|h'
    · exact hx.1 h' ((gap a d).trans hi.1) he
    exact hx.2 ⟨h',hl⟩ hi hξ hξ' he
  have hv := len_ae hs
  rw [measureReal_def volume (Ici (σ l)),unitInterval.volume_Ici,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (σ l).2.2)] at hv
  exact hv.trans_eq (show 1-(1-(l:ℝ)) = _ from sub_sub_cancel _ _)

include b in
theorem cross (hlt : (l:ℝ)<t g) :
    ∀ᵐ v:T, v.1 ∈ Ioo (σ β) (σ l) → lowerCut (flipOuter g) < v.2.1 →
      v.2.1 < lowerCut g → lowerCut (flipOuter g) < v.2.2 → h v = true := by
  have mp : MeasurePreserving (fun z:T => (z.1,z.2.1)) volume volume :=
    measurePreserving_fst.comp volume_preserving_prodAssoc.symm
  have hl : (l:ℝ) < firstLow f := by rw [end_cut a b];exact hlt
  filter_upwards [mp.quasiMeasurePreserving.ae (wing_cap a c ha d),
    measurePreserving_snd.quasiMeasurePreserving.ae (c.out_flat a),
    weak_response c.meas c.opt] with v hn hd hw hi hξ hξ' hz
  by_contra hb
  have h₁ : N h v.1 v.2.1 ≤ (l:ℝ) := hn hi hξ hξ'
  have h₂ : D h v.2.1 v.2.2 ≤ 1-(firstLow f:ℝ) := hd hz
  have h₃ : 1-0/2 ≤ N h v.1 v.2.1 + D h v.2.1 v.2.2 := hw.2 (Bool.eq_false_iff.mpr hb)
  linarith only [h₁,h₂,h₃,hl]

#print axioms cross


end Colouring.Continuum.CrossStrip
