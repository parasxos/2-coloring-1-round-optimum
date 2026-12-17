module

public import SharpLargeLow

@[expose] public section


/-! A12 §5. A second application of the ordered comparison forces
the prior action on all of Y. It also excludes two adjacent holes. -/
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
lemma second_price :
    ∀ᵐ v:Pair, v.1 ∈ Y l r → v.2 ∈ J g l → (l:ℝ)<N h v.1 v.2 →
      t g < N h v.1 v.2 ∧ Hessian.D h v.1 v.2 ≤ q g-m₀ f g l := by
  filter_upwards [OneFlat.cells a b c,measurePreserving_fst.quasiMeasurePreserving.ae
    (coverage a b c d hr)] with v hv hc hi hj hn
  have he := hv ((d.high hr).trans hi.1) hi.2 hj.1 hj.2
  have hp : 0 ≤ c₀ f g l := div_nonneg (a.active.proj.budgets a.active.sel).Ap d.ht.le
  have hu := d.cost.trans_le (sub_le_self _ (sub_nonneg.mpr (show t g≤q g from a.term.sel.orient)))
  obtain ⟨hl,hd⟩ := margin_test (upos a.term.sel) d.room hp hu he (hc hi) hn
  exact ⟨hl,by unfold m₀;linarith only [hd]⟩

lemma high_rows :
    ∀ᵐ v:Pair, v.1 ∈ Y l r → v.2 ∈ J g l →
      ∀ x x':I, x∈Y l r → x'∈Y l r → g (x,v.1,v.2)=g (x',v.1,v.2) := by
  filter_upwards [second_price a b c d hr,OneFlat.cover a c,force_rank a c,
    ae_before c.residual] with v hv hc hf he hi hj x x' hx hx'
  have hu : ∀ i:I, i∈Y l r → (g (i,v.1,v.2)=true ↔ (l:ℝ)<N h v.1 v.2) := by
    intro i hi'
    constructor
    · intro h'
      have hn := hc (d.inside a hr hi).1 hi.2 hj.1 hj.2 i h'
      linarith only [hn,show (i:ℝ)<1-(l:ℝ) from hi'.2]
    intro hn
    have hh := (hv hi hj hn).2
    obtain ⟨w,hw,hw',hw₁,hw₂⟩ := choose_rank hi'.1 ((hf hi.2).and he)
    have hw₃ := hw'.trans hi'.2
    have he' : exc g w < m₀ f g l := by
      rw [exc_off (OneFlat.flat a b) ((d.high hr).trans hw).le]
      exact d.margin
    have hh' := hw₁ hw₃ _ hh he'
    exact Bool.le_iff_imp.mp (a.flat.alt hw'.le le_rfl le_rfl)
      ((hw₂ hw₃ hi.2 hj.2).symm.trans hh')
  exact Bool.eq_iff_iff.mpr ((hu x hx).trans (hu x' hx').symm)

lemma high_ends (hx : x∈Y l r) (hy : y<σ l) (hz : z∈Y l r) : g (x,y,z)=true := by
  have he : exc g r < height g l := by
    rw [exc_off (OneFlat.flat a b) (d.high hr).le]; exact d.ht
  exact safe_low a b c d hr hx.1 hx.2 he hy hz

omit d hr in
lemma forward_step : ∀ᵐ v:Pair, edge g < v.1 → v.1 < σ l → v.2 ∈ J g l → v.2 ≤ v.1 →
    t g ≤ N h v.1 v.2 → 1-(v.2:ℝ) ≤ Hessian.D h v.1 v.2 := by
  filter_upwards [OneFlat.cells a b c,ae_after (c.earlier a)] with v hv he hi hi' hj hy ht
  have hh := hv hi hi' hj.1 hj.2
  have hx : ∃ x:I, x<v.1 ∧ g (x,v.1,v.2)=true := by
    by_contra! hne
    have hs : {x | h (x,v.1,v.2)=true} ≤ᵐ[volume] Ici v.1 := by
      filter_upwards [hh.same] with x hx hw
      exact le_of_not_gt (fun h₀ => hne x h₀ ((hx (h₀.trans hi')).symm.trans hw))
    have hu := len_ae hs
    rw [measureReal_def volume (Ici _),unitInterval.volume_Ici,
      ENNReal.toReal_ofReal (sub_nonneg.mpr v.1.2.2)] at hu
    have hu' : N h v.1 v.2 ≤ 1-(v.1:ℝ) := hu
    linarith only [hu',ht,show 1-t g < (v.1:ℝ) from hi]
  obtain ⟨x,hx,hx'⟩ := hx
  rw [← ResetData.length]
  refine len_ae (show Ioi v.2 ≤ᵐ[volume] ResetData.outSet h v.1 v.2 from ?_)
  filter_upwards [he,hh.rows,volume.ae_ne (σ l)] with w hw hw' hn hw₁
  rcases lt_or_gt_of_ne hn with h₀|h₀
  · exact (hw' h₀).trans (Bool.le_iff_imp.mp (a.flat.alt hx.le hy
      (le_of_lt (show v.2<w from hw₁))) hx')
  exact hw ((left_core a.term.sel).trans hi) hj.1 hw₁ h₀

lemma before_small :
    ∀ᵐ v:T, v.1 ∈ Y l r → v.2.1∈J g l → exc g v.2.1 ≥ height g l →
      v.2.2∈J g l → g v=true := by
  have mp : MeasurePreserving (fun z:T => (z.1,z.2.1)) volume volume :=
    measurePreserving_fst.comp volume_preserving_prodAssoc.symm
  have ho := c.out_flat a
  rw [OneFlat.end_cut a b] at ho
  filter_upwards [mp.quasiMeasurePreserving.ae (second_price a b c d hr),
    mp.quasiMeasurePreserving.ae (forward_step a b c),c.residual,
    weak_bit c.meas c.opt,measurePreserving_snd.quasiMeasurePreserving.ae ho]
    with v hv hw hi hs ho hx hy hπ hz
  have h₀ : 0 < height g l := d.ht
  have hu : (v.2.1:ℝ)-q g ≤ c₀ f g l :=
    (le_div_iff₀ h₀).mpr ((mul_le_mul_of_nonneg_left hπ (sub_nonneg.mpr hy.1.le)).trans
      (area_at a hy.1 hy.2.le))
  have hi' := (d.high hr).trans hx.1
  have h₁ : v.2.1 < edge g := lt_of_not_ge fun h' => h₀.not_ge
    (hπ.trans_eq (exc_off (OneFlat.flat a b) h'))
  by_contra hb
  have he := hs.2 (fun h' => hb ((hi hx.2 hy.2 hz.2).symm.trans h'))
  have hh : Hessian.D h v.2.1 v.2.2 ≤ 1-t g := ho (a.term.sel.orient.trans_lt hz.1)
  have hn : t g ≤ N h v.1 v.2.1 := by linarith only [he,hh]
  have ht : (l:ℝ)<t g := unitInterval.symm_lt_symm.mp d.room
  have hp := (hv hx hy (ht.trans_le hn)).2
  have hg := hw hi' hx.2 hy (h₁.trans hi').le hn
  have hc := d.cost
  unfold u gap at hc
  linarith only [hg,hp,hu,hc,d.margin]

#print axioms high_rows
#print axioms before_small
end Colouring.Continuum.Large
