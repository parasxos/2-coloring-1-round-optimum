module

public import TreeSplitDelta
public import TreeSplitInterp

@[expose] public section


/-! A09. A split has gain proportional to the product of its two
widths. If either rule is optimal then the gain cannot vanish. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip.Split
open ZPlateau Colouring.Tree
open Collapse (Bounded bbits)

variable {f g h k : Rule} {e X s m l β r d : I} {w : I → ℝ} {Y Z : Set I}

lemma btensor {a b c : I → ℝ} (ha : Bounded a) (hb : Bounded b) (hc : Bounded c) :
    Bounded (tensor a b c) :=
  (ha.comp measurable_fst).mul ((hb.comp measurable_snd.fst).mul (hc.comp measurable_snd.snd))

lemma tensor_int (a b c : I → ℝ) :
    (∫ x, tensor a b c x) = (∫ i, a i)*((∫ i, b i)*(∫ i, c i)) := by
  unfold tensor
  rw [Measure.volume_eq_prod,integral_prod_mul a (fun z : Pair => b z.1*c z.2),
    Measure.volume_eq_prod,integral_prod_mul b c]

namespace Block
variable (b : Block g h r d) (a : Endpoint f g e X s m) (t₀ : Division Y Z r d)
    (hd : σ (firstLow f) ≤ d)
include b a t₀ hd

theorem weighted (c : ℝ) :
    value (cut g h r Y Z) (weight (mark g) c)-value h (weight (mark g) c) =
    volume.real Y*volume.real Z*adjust g r d (weight (mark g) c) := by
  let w := weight (mark g) c
  have hw := bweight (bmark g) c
  have hy := hw.indicator t₀.my
  have hz := hw.indicator t₀.mz
  have hi := btensor hy hz (cost_bd a.flat.flip.alt d hw (base g w))
  have hj := btensor (cost_bd a.flat.alt r hw (base g w)) hy hz
  have hY : Y ⊆ Ioi (lowerCut g) := fun _ h => (gap a hd).trans (t₀.left h).1
  have hZ : Z ⊆ Ioi (lowerCut g) := fun _ h => (gap a hd).trans (t₀.right h).1
  rw [int_val b.meas (t₀.cut_meas g b.meas) hw,integral_congr_ae (delta a b t₀ hd hw),
    integral_sub hi.int hj.int,tensor_int,tensor_int,integral_indicator t₀.my,
    integral_indicator t₀.mz,high_mass t₀.my hY,high_mass t₀.mz hZ,
    cost,cost,integral_indicator measurableSet_Ioo,integral_indicator measurableSet_Ioo,
    adjust]
  ring

theorem ordinary :
    value (cut g h r Y Z) 1-value h 1 = volume.real Y*volume.real Z*adjust g r d 1 := by
  simpa only [show weight (mark g) 0 = 1 from funext (fun z => by simp [weight])] using
    b.weighted a t₀ hd 0

theorem strict (hr : d < r) (hy : 0 < volume.real Y) (hz : 0 < volume.real Z)
    (ho : Optimal 0 h ∨ Optimal 0 (cut g h r Y Z)) : value (cut g h r Y Z) 1 ≠ value h 1 :=
  unequal a hd hr b.meas (t₀.cut_meas g b.meas) ho (mul_pos hy hz) (b.weighted a t₀ hd)

#print axioms strict
end Block
end Colouring.Continuum.Strip.Split
