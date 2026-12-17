module

public import TreeTerminalTie
public import TreeTerminalRatio

@[expose] public section


/-! P10. A positive first deviation below the terminal length
exceeds that length. It cannot occur in the short terminal branch. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open ZPlateau

structure ActiveProjection (f : Rule) (e X m : I) : Prop extends ProjectionEstimates f e X m where
  lowCap : ∀ᵐ y : I, (y:ℝ) < upperCut (flipOuter f) → upperTrace (flipOuter f) y ≤ m
  outer : ∀ᵐ i : I, i < σ m →
      (upperTrace f i:ℝ) ≤ upperCut f ∧
      (lowerCut f < upperTrace f i → q f+(1-(m:ℝ)) < (upperTrace f i:ℝ))

namespace ActiveProjection
variable {f : Rule} {e X m : I} (a : ActiveProjection f e X m)

include a

theorem positive : 0 < 1-(m:ℝ) := sub_pos.mpr a.high

theorem v_cap {y : I} (hy : y < lowerCut (flipOuter f)) :
    (upperTrace (flipOuter f) y:ℝ) ≤ 1-q f-(1-(m:ℝ)) :=
  a.upper_V a.lowCap hy

theorem initial :
    ∃ r : I, 0 < r ∧ r ≤ σ m ∧ ∀ᵐ i : I, i < r → upperTrace f i = lowerCut f := by
  obtain ⟨y,hy,hy'⟩ : ∃ y : I, 0 < y ∧ (upperTrace f y:ℝ) < q f+(1-(m:ℝ)) := by
    by_contra! h
    let x := q f+(1-(m:ℝ))
    have hx : x < 1 := by
      have hu := upos a.sel
      unfold u at hu
      unfold x
      linarith only [hu,a.low]
    let i : I := ⟨x,add_nonneg (qpos a.sel).le a.positive.le,hx.le⟩
    have he : i ≤ lowerCut f := le_iInf fun y => le_iInf fun hy => h y hy
    have he' : x ≤ q f := he
    unfold x at he'
    linarith only [he',a.positive]
  refine ⟨min y (σ m),lt_min hy a.positive,min_le_right _ _,?_⟩
  filter_upwards [a.outer,volume.ae_ne (0:I)] with i hi hn
  intro he
  obtain ⟨he₁,he₂⟩ := lt_min_iff.mp he
  have hh : (upperTrace f i:ℝ) < q f+(1-(m:ℝ)) :=
    lt_of_le_of_lt (upperTrace_mono a.sel.alt he₁.le) hy'
  exact le_antisymm (le_of_not_gt fun h => hh.not_ge ((hi he₂).2 h).le)
    (lowerCut_le_upperTrace f (lt_of_le_of_ne i.2.1 (Ne.symm hn)))

theorem width_zero (ha : area f ≤ (q f-(1-(m:ℝ)))*(1-(m:ℝ))) :
    ∀ᵐ i : I, i < σ m → upperTrace f i = lowerCut f := by
  filter_upwards [a.outer,volume.ae_ne (0:I)] with i hi hn
  intro h
  have hlo := lowerCut_le_upperTrace f (lt_of_le_of_ne i.2.1 (Ne.symm hn))
  apply le_antisymm _ hlo
  by_contra! h'
  have hu : (i:ℝ) < 1-(m:ℝ) := h
  have hl : (i:ℝ) < q f := hu.trans_le (a.low.trans a.proj.less.le)
  have he := area_ge_trace a.sel.meas a.sel.alt a.sel.min (w:=i) (x:=(upperTrace f i:ℝ))
    hl.le (fun _ hz => upperTrace_mono a.sel.alt hz.le)
  linarith only [he,ha,mul_pos (sub_pos.mpr hu) a.positive,
    mul_pos (sub_pos.mpr ((hi h).2 h')) (sub_pos.mpr hl)]

theorem short_eq (hb : 1-(m:ℝ) < bCut f) :
    1-(m:ℝ) = t f-area (flipOuter f)/(u f-((X:ℝ)-q f)) := by
  have he := a.length
  unfold terminalLength at he
  exact he.trans (min_eq_right ((min_lt_iff.mp (he.symm.trans_lt hb)).resolve_left
    (lt_irrefl _)).le)

theorem short_product (hb : 1-(m:ℝ) < bCut f) :
    (t f-(1-(m:ℝ)))*(u f-((X:ℝ)-q f)) = area (flipOuter f) := by
  have hd : 0 < u f-((X:ℝ)-q f) := by
    unfold u
    linarith only [a.Xhigh]
  rw [a.short_eq hb,sub_sub_cancel,div_mul_cancel₀ _ hd.ne']

theorem short_ratio (hb : 1-(m:ℝ) < bCut f) : 0.25*q f < t f := by
  apply (a.proj.budgets a.sel).ratio_low hb (a.long hb).le a.low (a.short_product hb)
  exact (a.tie_bound a.lowCap).trans (mul_le_mul_of_nonneg_left a.proj.j_bound (by norm_num))

theorem short_gap (hb : 1-(m:ℝ) < bCut f) :
    (X:ℝ)-q f < 1-(m:ℝ) ∧ 0.805*t f < 1-(m:ℝ) := by
  have hr := a.short_ratio hb
  have hu := upos a.sel
  have ht := tpos a.sel
  have hq := qpos a.sel
  have hx : (X:ℝ)-q f ≤ 0.184*u f := by
    apply le_of_mul_le_mul_right _ ht
    linarith only [a.Xcap,mul_lt_mul_of_pos_right hr hu]
  have hb' : bCut f ≤ 2.04*t f := by linarith only [hr,a.bcap,ht]
  have hp : 0.88*area (flipOuter f) ≤ 0.046*u f*(t f+bCut f) := by
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 0.88)).mp a.rightArea
  have h₀ : 0.805*t f < 1-(m:ℝ) := by
    apply lt_of_mul_lt_mul_left _ hu.le
    linarith only [hp,a.short_product hb,mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr a.low),
      mul_le_mul_of_nonneg_left hb' hu.le,mul_pos ht hu]
  have h₁ : u f < 1.044*q f := by
    have he := a.sel.cuts.2.2.2.2.1
    unfold u
    linarith only [he,a.short hb]
  exact ⟨by linarith only [h₀,hx,h₁,hr,hq],h₀⟩

theorem short_zero (hb : 1-(m:ℝ) < bCut f) :
    ∀ᵐ i : I, i < σ m → upperTrace f i = lowerCut f := by
  filter_upwards [a.outer,volume.ae_ne (0:I)] with i hi hn
  intro he
  have h₀ := hi he
  apply le_antisymm _ (lowerCut_le_upperTrace f (lt_of_le_of_ne i.2.1 (Ne.symm hn)))
  by_contra! hh
  linarith only [(a.short_gap hb).1,a.Xlow,h₀.1,h₀.2 hh]

#print axioms initial
#print axioms short_zero

end ActiveProjection
end Colouring.Continuum
