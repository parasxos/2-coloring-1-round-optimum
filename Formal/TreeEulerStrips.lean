module

public import TreeEulerShift

@[expose] public section


/-! R10. Sum the first marker charge over the equal strips. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Mark
open ZPlateau Hessian Strip Large
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

def stripPay (f g : Rule) (l : I) :=
  let d := Large.gap g
  let e := bCut f
  d*l*((q g-2*d)*(1-q g-e) - (1-2*d-e)*((l:ℝ)-e)/2 + ((l:ℝ)-e)*(2*(l:ℝ)-e)/6)

lemma first_row (g : Rule) (hh : Measurable h) :
    Bounded (fun x:I => ∫ y in high g, firstPart g h (x,y)) := by
  let S := {v:Pair | v.2∈high g}
  have he : (fun x:I => ∫ y in high g, firstPart g h (x,y)) =
      fun x => ∫ y:I, S.indicator (firstPart g h) (x,y) := by
    funext x
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y∈high g
    · rw [indicator_of_mem hy,indicator_of_mem (show (x,y)∈S from hy)]
    rw [indicator_of_notMem hy,indicator_of_notMem (show (x,y)∉S from hy)]
  rw [he]
  exact ((firstPart_bd g hh).indicator (show MeasurableSet S from
    measurableSet_Ioi.preimage measurable_snd)).row

include a b c
theorem prefix_charge :
    (∫ v in Ioi (σ l) ×ˢ high g, firstPart g h v) = stripPay f g l := by
  rw [Measure.volume_eq_prod,setIntegral_prod _ (firstPart_bd g c.blocks.meas).int.integrableOn]
  refine strip_sum a b c (first_row g c.blocks.meas) ?_
  filter_upwards [ae_fwd (strip_pairs a b c).1,c.blocks.blocks.interior] with x hx hx' hx₀
  have hh := (child_gap a c.blocks).1.le.trans (hx' hx₀).1
  let k := Large.gap g*(q g-1+(p.hi x:ℝ)-2*Large.gap g)
  have he : (∫ y in high g, firstPart g h (x,y)) = ∫ _ in Ioo (lowerCut g) (p.lo x), k := by
    rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards [hx] with y hy
    by_cases h₀ : lowerCut g < y
    · rw [indicator_of_mem (show y∈high g from h₀),firstPart]
      have hv := hy hx₀ h₀
      by_cases h₁ : y < p.lo x
      · rw [ite_eq_left h₁] at hv
        rw [hv.1,hv.2,indicator_of_mem (show y∈Ioo (lowerCut g) (p.lo x) from ⟨h₀,h₁⟩)]
        unfold k
        ring
      rw [ite_eq_right h₁] at hv
      rw [hv,mul_zero,indicator_of_notMem
        (show y∉Ioo (lowerCut g) (p.lo x) from fun he => h₁ he.2)]
    rw [indicator_of_notMem (show y∉high g from h₀),indicator_of_notMem
      (show y∉Ioo (lowerCut g) (p.lo x) from fun he => h₀ he.1)]
  rw [he,setIntegral_const,smul_eq_mul,massIoo hh,mul_comm]
  rfl

theorem strip_removed :
    (∫ v in high g ×ˢ high g, firstPart g h v) =
      (∫ v in Strip.J g l ×ˢ Strip.J g l, firstPart g h v) + stripPay f g l := by
  rw [split_first measurableSet_Ioi (firstPart_bd g c.blocks.meas) (child_gap a c.blocks).1.le,
    prefix_charge a b c]
  congr 1
  rw [← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioi),
    ← integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  apply integral_congr_ae
  filter_upwards [(strip_pairs a b c).2.1,measurePreserving_snd.quasiMeasurePreserving.ae
    (volume.ae_ne (σ l))] with v hv hn
  by_cases hw : v∈Strip.J g l ×ˢ high g
  · rw [indicator_of_mem hw]
    rcases lt_or_gt_of_ne hn with h₁|h₁
    · rw [indicator_of_mem (show v∈Strip.J g l ×ˢ Strip.J g l from ⟨hw.1,hw.2,h₁⟩)]
    rw [indicator_of_notMem (show v∉Strip.J g l ×ˢ Strip.J g l from fun h => h₁.not_gt h.2.2),
      firstPart,hv hw.1 h₁,mul_zero]
  rw [indicator_of_notMem hw,indicator_of_notMem (show v∉Strip.J g l ×ˢ Strip.J g l
    from fun h => hw ⟨h.1,h.2.1⟩)]

#print axioms strip_removed
end Colouring.Continuum.Residual.Mark
