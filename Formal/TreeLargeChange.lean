module

public import LargeVolume
public import TreeSplitValue

@[expose] public section


/-! A13. Direct comparison in a complemented interval. The fixed
price changes sign after subtracting the two exterior sections. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip Colouring.Tree
open Collapse (Bounded bbits)

variable {f g h k : Rule} {e X s m l r : I} {p : Blocks}

lemma price_change (hh : Measurable h) (hk : Measurable k) (τ : ℝ) :
    τ*M (event k)-J (event k)-(τ*M (event h)-J (event h)) =
    ∫ v : T, (bits k v-bits h v)*
      (τ-Split.inc h 1 (v.1,v.2.1)-Split.out k 1 v.2) := by
  have he := Split.int_val hh hk Bounded.one
  rw [Split.plain hh,Split.plain hk] at he
  simp only [Split.mass₃,Pi.one_apply,one_mul,integral_const,probReal_univ,one_smul] at he
  have hd : (τ-1)*(M (event k)-M (event h)) =
      ∫ v : T, (τ-1)*(bits k v-bits h v) := by
    rw [integral_const_mul,integral_sub (bbits hk).int (bbits hh).int,
      bits,bits,integral_indicator_one (event_meas hk),integral_indicator_one (event_meas hh)]
    rfl
  have hb := (bbits hk).sub (bbits hh)
  have hi := (hb.mul (((Bounded.const 1).sub
    ((Split.binc hh Bounded.one).comp (measurable_fst.prodMk measurable_snd.fst))).sub
      ((Split.bout hk Bounded.one).comp measurable_snd))).int
  calc
    _ = _ + (τ-1)*(M (event k)-M (event h)) := by
      exact show _ = M (event k)-J (event k)-(M (event h)-J (event h))+
        (τ-1)*(M (event k)-M (event h)) by ring
    _ = _ := by
      rw [he,hd,← integral_add hi (hb.int.const_mul (τ-1))]
      apply integral_congr_ae
      filter_upwards with v
      ring

def region (g : Rule) (r : I) := Ioo (lowerCut (flipOuter g)) r

lemma piece_sum (g : Rule) (r : I) (hk : Measurable k) {F : I → T}
    (hm : Measurable F) (_hr : lowerCut (flipOuter g) < r)
    (hi : ∀ z, F z ∈ region g r ×ˢ region g r ×ˢ region g r ↔ z ∈ region g r)
    (hb : ∀ᵐ z, (z < lowerCut (flipOuter g) → k (F z) ≠ true) ∧ (r < z → k (F z) = true)) :
    (∫ z, (1:I→ℝ) z * bits (decoder (piece g k r)) (F z)) =
      1-t g-(∫ z, (1:I→ℝ) z * bits k (F z)) := by
  have he : 1-t g = ∫ z, (Ioi (lowerCut (flipOuter g))).indicator (1:I→ℝ) z := by
    rw [integral_indicator_one measurableSet_Ioi,measureReal_def,unitInterval.volume_Ioi,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (lowerCut _).2.2)]
    rfl
  simp only [Pi.one_apply,one_mul]
  rw [he,← integral_sub (Bounded.one.indicator (show MeasurableSet (Ioi (lowerCut (flipOuter g))) from measurableSet_Ioi)).int ((bbits hk).comp hm).int]
  apply integral_congr_ae
  filter_upwards [hb,volume.ae_ne (lowerCut (flipOuter g)),volume.ae_ne r] with z hz hn hm'
  have hu : F z ∈ piece g k r ↔ k (F z) ≠ true ∧ z ∈ region g r :=
    and_congr Iff.rfl (hi z)
  rw [bits,event_decoder,bits]
  rcases lt_or_gt_of_ne hn with hl|hl
  · have hw := hz.1 hl
    simp [indicator,hu,region,event,hw,hl.not_gt]
  rcases lt_or_gt_of_ne hm' with hs|hs
  · by_cases hw : k (F z) = true <;> simp [indicator,hu,region,event,hw,hl,hs]
  simp [indicator,hu,region,event,hz.2 hs,hl]

#print axioms price_change
#print axioms piece_sum
end Colouring.Continuum.Large
