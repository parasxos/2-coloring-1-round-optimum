module

public import SharpLargeMiddle

@[expose] public section


/-! A12 §6. Interior limits after identifying the full columns.
All assertions use original ranks, so they also apply when the last
strip ends at a discontinuity. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip
open Hessian (N)

variable {f g h : Rule} {e X s m l y z ξ i j r x x₀ : I} {p : Blocks}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Prefix f g h l p) (d : Active f g l) (hr : Zone g l r)

include a b d hr
lemma first_limit (hj : j∈Z g r) :
    ∃ v:I, v < σ l ∧ ∀ z:I, v < z → ∀ y:I, small g<y → g (z,j,y)=true := by
  obtain ⟨x,hx,hx'⟩ := exists_between d.room
  obtain ⟨k,hk,hk'⟩ := exists_between hj.2
  have ht := d.full a hr (show k ∈ Z g r from ⟨hj.1.trans hk,hk'⟩) (show x∈J g l from ⟨(left_core a.term.sel).trans hx,hx'⟩)
  obtain ⟨v,hv,hv'⟩ := exists_between ht
  refine ⟨v,hv',fun z hz y hy => ?_⟩
  have he := degree_full a b
  rw [Measure.volume_eq_prod] at he
  obtain ⟨w,hw,hw',h₀⟩ := choose_rank hz (Measure.ae_ae_of_ae_prod he)
  obtain ⟨j',hj₁,hj₂,h₁⟩ := choose_rank hk h₀
  have hn : N g w j' < t g := by
    refine (N_upper a.flat.alt (x:=x) ?_).trans_lt
      (by linarith only [show 1-t g < (x:ℝ) from hx])
    intro h
    exact (hv.trans hw).not_ge (threshold_of_bit a.flat.alt
      (Bool.le_iff_imp.mp (a.flat.alt le_rfl le_rfl hj₂.le) h))
  have hd : 1-t g ≤ Hessian.D g w j' := h₁ hn
  have hs : g (w,j',y)=true := by
    by_contra hb
    have he := N_upper (flipOuter_alt a.flat.alt) (x:=y) (y:=j') (z:=w) hb
    change Hessian.D g w j' ≤ 1-(y:ℝ) at he
    linarith only [hd,he,show t g < (y:ℝ) from hy]
  exact Bool.le_iff_imp.mp (a.flat.alt hw'.le hj₁.le le_rfl) hs

omit b in
lemma center_limit (hj : j∈Z g r) (hx : x∈J g l) :
    ∃ v:I, v<σ l ∧ ∀ z:I, v<z → g (x,z,j)≠true :=
  ⟨_,d.full a hr hj hx,fun _ hz h => hz.not_ge (threshold_of_bit a.flat.alt h)⟩

omit b hr in
lemma last_limit (hx : x∈J g l) (hy : y<σ l) :
    ∃ v:I, v<σ l ∧ ∀ z:I, v<z → g (x,y,z)=true := by
  have he : l < outDeg g (x,y) := by
    by_contra! h
    have hs := row_location a.flat.meas a.flat.alt (out_support a.flat.alt hx hy h)
    change (x:ℝ)-q g ≤ rows g l at hs
    linarith only [hs,d.zero,show q g < (x:ℝ) from hx.1]
  obtain ⟨w,hw,ht⟩ := cut_low he
  exact ⟨w,hw,fun z hz => Bool.le_iff_imp.mp (a.flat.alt le_rfl le_rfl hz.le) ht⟩

include c
lemma middle_all :
    ∀ᵐ x:I, x∈J g l → ∀ᵐ z:I, z∈Y l r → ∀ i j:I, i∈Y l r → j∈Y l r →
      g (x,i,z)=g (x,j,z) := by
  filter_upwards [middle a b c d hr] with x hx hx'
  filter_upwards [hx hx'] with z hz hz' i j hi hj
  obtain ⟨k,hk,hk',h₀⟩ := choose_rank (lt_min hi.1 hj.1) (hz hz')
  obtain ⟨hk₁,hk₂⟩ := lt_min_iff.mp hk'
  obtain ⟨w,hw,hw',h₁⟩ := choose_rank (max_lt hi.2 hj.2) (h₀ ⟨hk,hk₁.trans hi.2⟩)
  obtain ⟨hw₁,hw₂⟩ := max_lt_iff.mp hw
  have he := h₁ ⟨hi.1.trans hw₁,hw'⟩
  have hi₀ : g (x,i,z)=g (x,k,z) := le_antisymm (a.flat.alt le_rfl hk₁.le le_rfl)
    (he.trans_le (a.flat.alt le_rfl hw₁.le le_rfl))
  have hj₀ : g (x,j,z)=g (x,k,z) := le_antisymm (a.flat.alt le_rfl hk₂.le le_rfl)
    (he.trans_le (a.flat.alt le_rfl hw₂.le le_rfl))
  exact hi₀.trans hj₀.symm

#print axioms first_limit
#print axioms last_limit
#print axioms middle_all
end Colouring.Continuum.Large
