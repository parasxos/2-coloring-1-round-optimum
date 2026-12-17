module

public import SharpLargeRectangle

@[expose] public section


/-! A12 §4. Full rows are incompatible with positive initial-shell
gain. The response is used only on the original optimal rule. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip
open Hessian (N)

variable {f g : Rule} {e X s m l y z ξ i r : I} (a : Endpoint f g e X s m)
  (b : FlatLow f (lowerCut (flipOuter f))) (hl : edge g < σ l)

private lemma pick {x y : I} {P : I → Prop} (h : x<y) (hp : ∀ᵐ i, P i) :
    ∃ i ∈ Ioo x y, P i := by
  obtain ⟨v,hv,_,he⟩ := sample h hp
  exact ⟨v 0,hv 0,he 0⟩

include a b hl

lemma full_charge (hi : i=small g ∨ i=lowerCut g)
    (hp : rows g l < 1-(i:ℝ)-q g) :
    ∀ᵐ x:I, x ∈ F g l → cols g l ≤ 1-(i:ℝ)-q g+exc g x := by
  have hh := a.term.sel.response
  rw [Measure.volume_eq_prod] at hh
  filter_upwards [price_high a,Measure.ae_ae_of_ae_prod hh] with x hx hres hx'
  let V := Strip.fullCols (lowerCut g) (σ l) (centralTrace g l)
  have he (r : I) (hr : r∈V) : (r:ℝ) ≤ 1-(i:ℝ)+exc g x := by
    obtain ⟨v,hv,hv'⟩ := rectangle a b hl hi hp hr
    obtain ⟨z,hz,hz',hz''⟩ := pick (max_lt hv ((left_core a.term.sel).trans hl))
      (hv'.and (ae_rev hres))
    obtain ⟨hz₁,hz₂⟩ := max_lt_iff.mp hz.1
    have ht := row_full a.flat.alt hx' (show z∈J g l from ⟨hz₂,hz.2⟩)
    obtain ⟨y,hy,hy',hy''⟩ := pick ht ((hz' hz₁).and hz'')
    have h₀ : 1 ≤ N g x y + Hessian.D g y z := by
      by_contra! h
      exact hy.1.not_ge (threshold_of_bit a.flat.alt (hy''.mpr h))
    linarith only [h₀,hx y (hy.2.trans_le (σ l).2.2),hy' hy.2]
  let R : I := ⟨min 1 (1-(i:ℝ)+exc g x),
    le_min zero_le_one (add_nonneg (sub_nonneg.mpr i.2.2) measureReal_nonneg),min_le_left _ _⟩
  have hr : lowerCut g ≤ R :=
    le_min (lowerCut g).2.2 (by
      change q g ≤ 1-(i:ℝ)+exc g x
      linarith only [show q g < 1-(i:ℝ) from sub_pos.mp (lt_of_le_of_lt measureReal_nonneg hp),
        show 0 ≤ exc g x from measureReal_nonneg])
  have hs : V ⊆ Ioc (lowerCut g) R :=
    fun r h => ⟨h.1.1,le_min r.2.2 (he r h)⟩
  have h := measureReal_mono (μ:=volume) hs
  rw [measureReal_def volume (Ioc _ _),unitInterval.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (show (lowerCut g:ℝ) ≤ (R:ℝ) from hr))] at h
  refine h.trans ?_
  change (R:ℝ)-q g ≤ _
  linarith only [show (R:ℝ) ≤ 1-(i:ℝ)+exc g x from min_le_right _ _]

lemma paid_rows (hp : rows g l < u g) (hv : u g < cols g l) (hr : 0 < rows g l) :
    u g-gap g ≤ rows g l ∧ rows g l*(cols g l-u g) ≤ area f := by
  constructor
  · by_contra! h
    have he : rows g l < 1-(lowerCut g:ℝ)-q g := by
      change rows g l < 1-q g-q g
      unfold u gap at h
      linarith only [h]
    have hn : volume (F g l) ≠ 0 := by
      intro hh
      have hh' : rows g l = 0 := by rw [rows,measureReal_def,show volume _ = 0 from hh]; rfl
      exact hr.ne' hh'
    obtain ⟨x,hx,hx'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hn
      (ae_restrict_of_ae (full_charge a b hl (Or.inr rfl) he))
    have hh : cols g l ≤ 1-q g-q g+exc g x := hx' hx
    unfold u at hv
    linarith only [hh,hv,OneFlat.exc_bound a b hx.1.1]
  have he : rows g l < 1-(small g:ℝ)-q g := by
    change rows g l < 1-t g-q g
    unfold u at hp
    linarith only [hp]
  have hm := fullRows_meas (central_bd a.flat.meas l) (lowerCut g) (σ l)
  have hh : (∫ _ in F g l, cols g l-u g) ≤ ∫ x in F g l, exc g x := by
    apply setIntegral_mono_on_ae (integrable_const _) (exc_int g).integrableOn hm
    filter_upwards [full_charge a b hl (Or.inl rfl) he] with x hx hx'
    have h₁ : cols g l ≤ 1-t g-q g+exc g x := hx hx'
    unfold u
    linarith only [h₁]
  rw [setIntegral_const,smul_eq_mul] at hh
  exact hh.trans ((setIntegral_mono_set (s := F g l) (exc_int g).integrableOn
    (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun _ h => h.1)).trans (price_total a l))

theorem no_rows {S : ℝ} (hd : gap g < u g) (he : area f ≤ gap g*(u g-gap g))
    (hk : area f ≤ (u g-gap g)^2)
    (h2 : gap g ≤ 2*height g l) (h16 : (u g)^2 ≤ 16*height g l*gap g)
    (hs : 0 < S) (hs' : u g*height g l*(gap g-height g l) < S)
    (hS : S ≤ trace g l-baseline f g (σ l)) :
    rows g l = 0 ∧ 0 < β g l ∧ β g l < height g l := by
  obtain ⟨hp,hb,hb',h⟩ := active_projection a b hl he h2 h16 hs hs' hS
  refine ⟨le_antisymm ?_ measureReal_nonneg,hb,hb'⟩
  by_contra! hr
  have he' : height g l-β g l = cols g l-u g := by rw [β,height_id];ring
  have hv : u g < cols g l := sub_pos.mp (he'.symm.trans_gt (sub_pos.mpr hb'))
  obtain ⟨hp',ha⟩ := paid_rows a b hl hp hv hr
  rw [← he'] at ha
  exact cap_empty (sub_nonneg.mpr a.term.sel.orient) hd hp' hp hb hb' hs hs' h ha hk

#print axioms no_rows
end Colouring.Continuum.Large
