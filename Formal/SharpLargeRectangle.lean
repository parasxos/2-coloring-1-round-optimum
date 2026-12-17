module

public import SharpLargeDegree
public import SharpLargeActive

@[expose] public section


/-! A12 §4. Short rows force high incoming degrees throughout a
rectangle. Every full column yields a complementary upper bound on
the outgoing length in the same rectangle. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip
open Hessian (N W)
open Collapse (Bounded)

variable {f g : Rule} {e X s m l y z ξ i r : I} (a : Endpoint f g e X s m)
  (b : FlatLow f (lowerCut (flipOuter f))) (hl : edge g < σ l)

include a hl
lemma near_top (hi : small g ≤ i) (hp : rows g l < 1-(i:ℝ)-q g) :
    ∃ z₀ : I, z₀ < σ l ∧
      ∀ y z : I, y < σ l → z₀ < z → (i:ℝ) < N g y z := by
  have ht := unitInterval.symm_le_symm.mpr hi
  have hw : σ i < σ l := ht.trans_lt hl
  have hq : lowerCut g < σ i :=
    show q g < 1-(i:ℝ) from sub_pos.mp (lt_of_le_of_lt measureReal_nonneg hp)
  have he : ¬ Ioo (lowerCut g) (σ i) ⊆ F g l := by
    intro he
    have hh := measureReal_mono (μ:=volume) he
    rw [massIoo hq.le] at hh
    exact hp.not_ge hh
  obtain ⟨x,hx,hx'⟩ := not_subset.mp he
  have hs : ∃ z∈J g l, σ l ≤ threshold g (x,z) := by
    by_contra! h
    apply hx'
    refine ⟨⟨hx.1,hx.2.trans hw⟩,?_⟩
    have hu : row (lowerCut g) (σ l) (centralTrace g l) x = ∫ _ in J g l, (1:ℝ) :=
      setIntegral_congr_fun measurableSet_Ioo (fun z hz =>
        indicator_of_mem (show (x,z)∈{p | threshold g p < σ l} from h z hz) _)
    rw [hu,setIntegral_const,smul_eq_mul,mul_one,massIoo (hq.trans hw).le]
  obtain ⟨z,hz,hz'⟩ := hs
  refine ⟨z,hz.2,fun y w hy hw' => ?_⟩
  have hT : g (x,y,w)=true := Bool.le_iff_imp.mp (a.flat.alt le_rfl le_rfl hw'.le)
    (bit_of_lt a.flat.alt (hy.trans_le hz'))
  exact lt_of_lt_of_le (show (i:ℝ)<1-(x:ℝ) by
    linarith only [show (x:ℝ) < 1-(i:ℝ) from hx.2])
    (inDeg_lower a.flat.alt (hx.2.trans_le (σ i).2.2) hT)

lemma full_height (hr : r∈Strip.fullCols (lowerCut g) (σ l) (centralTrace g l)) :
    ∃ z₀:I, z₀ < σ l ∧ ∀ z w:I, z₀<z → w<r → N g z w < t g := by
  obtain ⟨x,hx,hx'⟩ := exists_between hl
  have hxj : x ∈ J g l := ⟨(left_core a.term.sel).trans hx,hx'⟩
  have ht : threshold g (x,r) < σ l :=
    row_full (i:=lowerCut g) (l:=l) (x:=r) (y:=x) (flipOuter_alt a.flat.alt) hr hxj
  refine ⟨_,ht,fun z w hz hw => ?_⟩
  have he : g (x,z,w) ≠ true := fun h =>
    hz.not_ge (threshold_of_bit a.flat.alt (Bool.le_iff_imp.mp (a.flat.alt le_rfl le_rfl hw.le) h))
  exact (N_upper a.flat.alt he).trans_lt
    (by linarith only [show 1-t g < (x:ℝ) from hx])

include b
omit hl in
lemma rectangle_test (hi : i=small g ∨ i=lowerCut g) (hr : lowerCut g ≤ r) :
    ∀ᵐ p:Pair, edge g < p.2 → (i:ℝ) < N g p.1 p.2 →
      (∀ w:I, w<r → N g p.2 w < t g) →
      Hessian.D g p.1 p.2 ≤ 1-(i:ℝ)-((r:ℝ)-q g) := by
  have hi' : i ≤ lowerCut g := hi.elim (fun h => h.trans_le a.term.sel.orient) (·.le)
  filter_upwards [ae_after a.term.sel.response,ae_after (OneFlat.low_vanish a b),
    measurePreserving_snd.quasiMeasurePreserving.ae (ae_fwd (degree_full a b)),
    measurePreserving_snd.quasiMeasurePreserving.ae (ae_fwd (high_degree a))]
    with p hp hv hd hh he hn ht
  have hm : Bounded (fun w => bits g (p.1,p.2,w)) :=
    (Collapse.bbits a.flat.meas).comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))
  have hs : (∫ w, bits g (p.1,p.2,w)) ≤ 1-(i:ℝ)-(∫ _ in Ioo (lowerCut g) r, 1-(0:ℝ)) := by
    apply out_ceiling hm (Bounded.const _) (fun _ => (bits_bounds g _).2) hi'
    filter_upwards [hp,hv,hd,hh] with w hw hw' hd' hh'
    have h₀ (hb : g (p.1,p.2,w)=true) : N g p.1 p.2 + Hessian.D g p.2 w < 1 := hw.mp hb
    constructor
    · intro hw₁
      apply Hessian.W_false
      intro hb
      have hi₀ : t g ≤ (i:ℝ) := hi.elim (fun h => h.ge) (fun h => a.term.sel.orient.trans_eq h.symm)
      linarith only [hn,hi₀,h₀ hb,hd' (ht w hw₁.2)]
    intro hw₁
    apply Hessian.W_false
    intro hb
    rcases hi with h|h
    · exact hw' (a.term.sel.orient.trans_lt ((left_core a.term.sel).trans he)) (hw₁.trans_eq h) hb
    have hq : q g < N g p.1 p.2 := by rw [h] at hn; exact hn
    linarith only [h₀ hb,hq,hh' he (hw₁.trans_eq h)]
  rw [setIntegral_const,smul_eq_mul,massIoo hr,sub_zero,mul_one,
    Collapse.int_out a.flat.meas p] at hs
  exact hs

lemma rectangle (hi : i=small g ∨ i=lowerCut g)
    (hp : rows g l < 1-(i:ℝ)-q g)
    (hr : r∈Strip.fullCols (lowerCut g) (σ l) (centralTrace g l)) :
    ∃ z₀:I, z₀ < σ l ∧ ∀ᵐ z:I, z₀<z →
      ∀ᵐ y:I, y<σ l → Hessian.D g y z ≤ 1-(i:ℝ)-((r:ℝ)-q g) := by
  have hi' : small g ≤ i := hi.elim (·.ge) (fun h => a.term.sel.orient.trans_eq h.symm)
  obtain ⟨z₁,h₁,h₁'⟩ := near_top a hl hi' hp
  obtain ⟨z₂,h₂,h₂'⟩ := full_height a hl hr
  refine ⟨max (edge g) (max z₁ z₂),max_lt hl (max_lt h₁ h₂),?_⟩
  filter_upwards [ae_rev (rectangle_test a b hi hr.1.1.le)] with z hz h
  obtain ⟨he,hz'⟩ := max_lt_iff.mp h
  obtain ⟨hz₁,hz₂⟩ := max_lt_iff.mp hz'
  filter_upwards [hz] with y hy hy'
  exact hy he (h₁' y z hy' hz₁) (h₂' z · hz₂)

#print axioms near_top
#print axioms rectangle
end Colouring.Continuum.Large
