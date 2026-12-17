module

public import StrictMatchLayer

@[expose] public section


/-! K07. Evaluate the original decision table on the open interval
below the current prefix. The weighted charge is strictly separated
from the two high spectator costs. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large Colouring.Tree
variable {g h: Rule} {r l i d w x y: I} {p: Blocks}
variable (a:Source g r)
open Hessian (N D)
variable {β:I}
namespace Layer
variable (c:Fresh g h r l p) (t:Layer g h r l β)
include a c t


omit a t in
lemma idle_low :
    ∀ᵐ v:T,v.1<σ l → v.2.1<σ l → v.2.2<σ l → h v=g v := by
  filter_upwards [c.idle] with v hv h₁ h₂ h₃
  exact hv (.inl (fun h => h.2.2.elim h₁.not_gt (fun e => e.elim h₂.not_gt h₃.not_gt)))

omit c t in
lemma cut_cap :
    ∀ᵐ v:T,v.1<lowerCut g → cEdge g r<v.2.1 → g v ≠ true := by
  filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae
    (measurePreserving_snd.quasiMeasurePreserving.ae (volume.ae_ne (1:I)))] with v hn hx hy hg
  exact hy.not_ge (((threshold_of_bit a.pins.state.alt hg).trans
    (threshold_le_upperTrace _ _ (lt_of_le_of_ne v.2.2.2.2 hn))).trans (a.bound hx).le)

lemma level :
    ∀ᵐ p:Pair, p.1 ∈ Ioo (lowerCut g) (σ l) → p.2 ∈ Ioo (σ β) (σ l) →
      1-q g ≤ N g p.1 p.2 := by
  have hw:σ β<σ l:=unitInterval.symm_lt_symm.mpr t.wider
  filter_upwards [ae_before (t.cube.and (idle_low c))] with v hv hx hy
  rw [q,←ResetData.length]
  apply len_ae
  filter_upwards [hv] with z hz hzq
  have hq:lowerCut g<z:=hzq
  change g (z,v.1,v.2)=true
  obtain ⟨i,hi,hu,hh⟩:=choose_rank (lt_min hq (a.qedge.trans ((t.gap a).trans hw))) hv
  obtain ⟨hi',hi''⟩:=lt_min_iff.mp hu
  exact Bool.le_iff_imp.mp (a.pins.state.alt hi'.le le_rfl le_rfl)
    ((hh.2 hi'' hx.2 hy.2).symm.trans (hh.1 ⟨hi,hi''⟩ hx hy))

omit c t in
lemma high_cap :
    ∀ᵐ p:Pair, cEdge g r < p.1 → p.2 < lowerCut g → 1-q g ≤ D g p.1 p.2 := by
  filter_upwards [ae_after a.high] with p hp hx hy
  rw [q,←ResetData.length]
  apply len_ae
  filter_upwards [hp] with z hz hzq
  exact hz hx hy hzq

lemma wing_vanish :
    ∀ᵐ v : T, v.1 ∈ Ioo (lowerCut g) (σ l) → v.2.1 ∈ Ioo (σ β) (σ l) →
      lowerCut (flipOuter g) < v.2.2 → v.2.2 < lowerCut g → g v ≠ true := by
  filter_upwards [at_first (level a c t),measurePreserving_snd.quasiMeasurePreserving.ae
    (high_cap a),show ∀ᵐ v:T,_ from a.pins.state.sign] with v hn hd hw hx hi hξ hξ' he
  have h₁ : 1-q g ≤ N g v.1 v.2.1 := hn hx hi
  have h₂ : 1-q g ≤ D g v.2.1 v.2.2 := hd ((t.gap a).trans hi.1) hξ'
  have h₃ : N g v.1 v.2.1 + D g v.2.1 v.2.2 ≤ 1-(r:ℝ) := hw.mp he
  linarith only [h₁,h₂,h₃,a.mid]

theorem wing_empty :
    ∀ᵐ v : T, v.1 ∈ Ioo (lowerCut g) (σ l) → v.2.1 ∈ Ioo (σ β) (σ l) →
      lowerCut (flipOuter g) < v.2.2 → v.2.2 < lowerCut g → h v ≠ true := by
  filter_upwards [wing_vanish a c t,idle_low c] with v he hi hx hy hz hz'
  rw [hi hx.2 hy.2 (hz'.trans (hx.1.trans hx.2))]
  exact he hx hy hz hz'

lemma wing_cap :
    ∀ᵐ u : Pair, u.1 ∈ Ioo (σ β) (σ l) → lowerCut (flipOuter g) < u.2 → u.2 < lowerCut g →
      N g u.1 u.2 ≤ (l:ℝ) := by
  filter_upwards [ae_before ((cut_cap a).and (wing_vanish a c t))] with u hu hi hξ hξ'
  have hs : {x : I | g (x,u.1,u.2) = true} ≤ᵐ[volume] Ici (σ l) := by
    filter_upwards [hu,volume.ae_ne (lowerCut g)] with x hx hq he
    change σ l ≤ x
    apply le_of_not_gt
    intro hl
    rcases lt_or_gt_of_ne hq with h'|h'
    · exact hx.1 h' ((t.gap a).trans hi.1) he
    exact hx.2 ⟨h',hl⟩ hi hξ hξ' he
  have hv := len_ae hs
  rw [measureReal_def volume (Ici (σ l)),unitInterval.volume_Ici,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (σ l).2.2)] at hv
  exact hv.trans_eq (show 1-(1-(l:ℝ)) = _ from sub_sub_cancel _ _)

omit c t in
lemma low_out : ∀ᵐ u:Pair,lowerCut (flipOuter g)<u.2 → D g u.1 u.2 ≤ 1-ZPlateau.t g := by
  filter_upwards [ae_after a.pins.last] with u hu ht
  rw [ZPlateau.t,q,←ResetData.length]
  apply len_ae
  filter_upwards [hu,volume.ae_ne (endT g)] with z hz hn he
  exact lt_of_le_of_ne (α := I) (le_of_not_gt fun h => ht.not_gt ((hz h).mp he).1) hn.symm

theorem cross :
    ∀ᵐ v:T, v.1 ∈ Ioo (σ β) (σ l) → lowerCut (flipOuter g) < v.2.1 →
      v.2.1 < lowerCut g → lowerCut (flipOuter g) < v.2.2 → h v = true := by
  filter_upwards [at_first (wing_cap a c t),
    measurePreserving_snd.quasiMeasurePreserving.ae (low_out a),
    show ∀ᵐ v:T,_ from a.pins.state.sign,c.idle] with v hn hd hw he hi hξ hξ' hz
  rw [he (.inl fun h => hξ'.not_gt h.2.1)]
  have h₁ : N g v.1 v.2.1 ≤ (l:ℝ) := hn hi hξ hξ'
  have h₂ : D g v.2.1 v.2.2 ≤ 1-ZPlateau.t g := hd hz
  have hl:=c.size
  unfold coreF at hl
  apply hw.mpr
  change N g v.1 v.2.1 + D g v.2.1 v.2.2 ≤ 1-(r:ℝ)
  linarith only [h₁,h₂,hl]

#print axioms cross
end Layer
end Colouring.Continuum.Residual.Arms.Step
