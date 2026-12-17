module

public import StrictCornerWidth

@[expose] public section


/-! W09. A reverse jump produces positive mass with arbitrarily small forward width. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)

open Hessian (W W_false W_true K F₂ Z kernel)
open ResetData
variable (d:Regime g h l)

def sideRange (g:Rule) (l:I) (δ ε:ℝ) :=
  {z|z∈narrow g l ∧ δ≤rightCost g l z ∧ leftCost g l z∈Icc 0 ε}
lemma sideRange_meas (hg:Measurable g) (l:I) (δ ε:ℝ) :
    MeasurableSet (sideRange g l δ ε) :=
  (narrow_meas hg l).inter ((measurableSet_le measurable_const (right_bd hg l).meas).inter
    ((left_bd hg l).meas measurableSet_Icc))

include a b c d
theorem width_range (hr:Strip.L g l*(r:ℝ)=cRank g l)
    (hx:lowerCut (flipOuter (residual g l))<x)
    (hu:∀ y:I,r<y → x≤upperTrace (flipOuter (residual g l)) y) :
    ∃ δ:ℝ,0<δ ∧ ∀ ε:ℝ,0<ε → 0<volume.real (sideRange g l δ ε) := by
  let k := residual g l
  let δ := Strip.L g l*((x:ℝ)-t k)
  have hq := (child_gap a c.blocks).1
  have hp : 0<Strip.L g l := sub_pos.mpr hq
  have he := Swap.cuts a b c d
  have ht : r<lowerCut (flipOuter k) := by
    change (r:ℝ)<t k
    apply lt_of_mul_lt_mul_left _ hp.le
    rw [hr,show Strip.L g l*t k=_ from he.2]
    exact d.phase.alpha
  have hb : r<lowerCut k := by
    change (r:ℝ)<q k
    apply lt_of_mul_lt_mul_left _ hp.le
    rw [hr,show Strip.L g l*q k=_ from he.1]
    exact c.right
  have hc : lowerCut k<1 := by
    change q k<1
    apply lt_of_mul_lt_mul_left _ hp.le
    rw [show Strip.L g l*q k=_ from he.1,mul_one,height_id]
    linarith only [c.total,α_pos c,c.pos]
  obtain ⟨z,_,hz,hz'⟩ := narrow_exists a b c d
  let u := ((σ l:ℝ)-z)/Strip.L g l
  have hl : (r:ℝ)<u := (lt_div_iff₀ hp).mpr (by rw [mul_comm,hr];linarith only [hz])
  refine ⟨δ,mul_pos hp (sub_pos.mpr hx),?_⟩
  intro ε hε
  have hs : 0< min ε (height g l/2) := lt_min hε (half_pos c.pos)
  obtain ⟨v,hv,hv'⟩ := exists_between (lt_min (lt_add_of_pos_right (q k) (div_pos hs hp)) (show q k<1 from hc))
  let v₀ : I := ⟨v,(lowerCut k).2.1.trans hv.le,(lt_min_iff.mp hv').2.le⟩
  obtain ⟨w,hw,hw'⟩ := stem_forward a b c hr v₀ hv
  by_contra! h
  have h₀ : volume (sideRange g l δ ε)=0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm h measureReal_nonneg)
  have hn : ∀ᵐ z:I,z∉sideRange g l δ ε := by
    simpa only [ae_iff,not_not,Set.setOf_mem_eq] using h₀
  obtain ⟨y,hy,hy',hi,hlr,hn⟩ := regular_between r.2.1
    (lt_min hl (lt_min (show (r:ℝ)<lowerCut k from hb)
      (lt_min (show (r:ℝ)<lowerCut (flipOuter k) from ht) (show (r:ℝ)<w from hw))))
    ((min_le_right _ _).trans ((min_le_left _ _).trans (lowerCut k).2.2))
    ((ι_mem hq).and ((rise_axis a b c d hr).and (ι_ae hq hn)))
  obtain ⟨hy₀,hy'⟩ := lt_min_iff.mp hy'
  obtain ⟨hy₁,hy'⟩ := lt_min_iff.mp hy'
  obtain ⟨hy₂,hy₃⟩ := lt_min_iff.mp hy'
  have hy₀' : z≤ι g l y := by
    change (z:ℝ)≤ι g l y
    rw [ι_val hq]
    have hi := (lt_div_iff₀ hp).mp hy₀
    rw [mul_comm] at hi
    linarith only [hi]
  have hR : δ≤rightCost g l (ι g l y) := by
    rw [hlr.2 hy₂]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (show (x:ℝ)≤_ from hu y hy) _) hp.le
  have hL : leftCost g l (ι g l y)< min ε (height g l/2) := by
    rw [hlr.1 hy₁]
    have he : (upperTrace k y:ℝ)<v := lt_of_le_of_lt (upperTrace_mono
      (residual_alt hq a.flat.alt) (show y≤w from le_of_lt hy₃)) hw'
    rw [mul_comm,←lt_div_iff₀ hp]
    exact sub_lt_iff_lt_add'.mpr (he.trans (lt_min_iff.mp hv').1)
  have hL₀ : 0≤leftCost g l (ι g l y) := sub_nonneg.mpr (i_rows a.flat.meas a.flat.alt hi.2)
  exact hn ⟨⟨⟨(ι_H hq he.2 hi).mpr hy₂,(ι_H hq he.1 hi).mpr hy₁⟩,
    (mono_right a.flat.meas a.flat.alt l hy₀').trans_lt hz',(lt_min_iff.mp hL).2⟩,
    hR,hL₀,(lt_min_iff.mp hL).1.le⟩

#print axioms width_range


end Colouring.Continuum.Residual.Arms
