module

public import TreeEulerCube

@[expose] public section


/-! R10. A low column receives every central omission and, above the
low centre interval, at least the whole initial height plus the gap. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Mark
open ZPlateau Hessian Strip Large
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i x y : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

private lemma local_peak (ha : Alternating g) (hx : i ≤ x) (hy : i ≤ y)
    (hs : 1 < (x:ℝ)+y) (hr : g (x,i,y)=true ↔ incident g (x,i,y)<1) :
    g (x,i,y)=true := by
  by_contra hn
  have hn₁ : N g x i ≤ 1-(x:ℝ) := by
    rw [← ResetData.length]
    exact measureReal_mono (show ResetData.inc g x i ⊆ Ioi x from fun z hz =>
      lt_of_not_ge fun h => hn (Bool.le_iff_imp.mp (ha h hx hy) hz))
  have hn₂ : D g i y ≤ 1-(y:ℝ) := by
    rw [← ResetData.length]
    exact measureReal_mono (show ResetData.outSet g i y ⊆ Ioi y from fun z hz =>
      lt_of_not_ge fun h => hn (Bool.le_iff_imp.mp (ha hx hy h) hz))
  apply hn
  apply hr.mpr
  change N g x i+D g i y<1
  linarith only [hn₁,hn₂,hs]

include a c
lemma low_cells (hα : height g l+Large.gap g ≤ α g l) :
    ∀ᵐ v:Pair, v.1∈Strip.J g l → v.2∈arm g l →
      nA g l v.2 ≤ incoming g h l v ∧
      (v.1 ∉ arm g l → height g l+Large.gap g ≤ incoming g h l v) := by
  have hh := c.blocks.meas
  have hg := a.flat.meas
  have hz : 0 < Large.gap g := lt_trans (show 0 < bCut f from a.active.bpos) c.width
  have hc := add_pos c.pos hz
  have hlim := hα.trans (Arms.α_cap g l)
  have he : 2*(l:ℝ)+(height g l+Large.gap g)+β g l < 1 := by
    have hu := c.total
    unfold u at hu
    linarith only [hα,hu,height_gap g l,show height g l = t g-l by
      change 1-(l:ℝ)-(1-t g) = t g-l
      ring,c.pos,hz]
  filter_upwards [ae_before c.blocks.residual,ae_before a.term.sel.response] with v hv hr hi hy
  have hi₀ : Bounded (fun z => W h z v.1 v.2) :=
    (Collapse.bbits hh).comp (measurable_id.prodMk measurable_const)
  constructor
  · have hb := ((central_bd hg l).comp
      ((measurable_id (α:=I)).prodMk (measurable_const (a:=v.2))))
    have hd : nA g l v.2 = ∫ z in Strip.J g l, 1-centralTrace g l (z,v.2) := by
      erw [integral_sub (integrable_const _) hb.int.integrableOn,
        setIntegral_const,smul_eq_mul,massIoo (child_gap a c.blocks).1.le,mul_one]
      rfl
    rw [hd]
    apply setIntegral_mono_on_ae ((Bounded.const 1).sub hb).int.integrableOn
      hi₀.int.integrableOn measurableSet_Ioo
    filter_upwards [hv] with z h h'
    simp only [id_eq]
    by_cases hw : threshold g (z,v.2) < σ l
    · rw [centralTrace,indicator_of_mem (show (z,v.2)∈{p | threshold g p<σ l} from hw),
        Pi.one_apply,sub_self]
      exact (bits_bounds _ _).1
    rw [centralTrace,indicator_of_notMem (show (z,v.2)∉{p | threshold g p<σ l} from hw),
      sub_zero,W_one ((h h'.2 hi.2 hy.1.2).trans (bit_of_lt a.flat.alt
        (hi.2.trans_le (le_of_not_gt hw))))]
  intro hn
  have hw : (∫ z in Arms.H g l (height g l+Large.gap g), W h z v.1 v.2) =
      ∫ _ in Arms.H g l (height g l+Large.gap g), (1:ℝ) := by
    apply setIntegral_congr_ae (Arms.H_meas _ _ _)
    filter_upwards [hv,hr] with z h h' hz
    have ht : (v.1:ℝ) ≤ (σ l:ℝ)-β g l := le_of_not_gt fun h => hn ⟨hi,h⟩
    have h₁ : v.1 ≤ z := (ht.trans (sub_le_sub_left c.right.le _)).trans hz.2.le
    have h₂ : v.1 ≤ v.2 := ht.trans hy.2.le
    have hs : 1 < (z:ℝ)+v.2 := by
      have hh := hz.2
      have hy' := hy.2
      rw [unitInterval.coe_symm_eq] at hh hy'
      linarith only [he,hh,hy']
    exact W_one ((h hz.1.2 hi.2 hy.1.2).trans (local_peak a.flat.alt h₁ h₂ hs h'))
  rw [setIntegral_const,smul_eq_mul,Arms.H_mass hc.le hlim,mul_one] at hw
  exact hw.symm.trans_le (setIntegral_mono_set hi₀.int.integrableOn
    (Eventually.of_forall fun _ => (bits_bounds _ _).1) (Eventually.of_forall fun _ h => h.1))

#print axioms low_cells
end Colouring.Continuum.Residual.Mark
