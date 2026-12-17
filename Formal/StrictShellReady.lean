module

public import StrictShellRows

@[expose] public section


/-! A07. Complete the estimates for the actual marker before taking limits. -/
open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}


namespace ShellLimit
variable (c : Endpoint f g e X s m) (b : Prefix f g h l p)
include c b

lemma col_center : ∀ᵐ i, σ (firstLow f) < i → ∀ᵐ y, y∈zone g l →
    Stripe.col ((mark h b.meas i).single g l).center y ≤ l := by
  filter_upwards [ae_fwd (ae_before (b.lower_pin c))] with i hi hiq
  filter_upwards [hi] with y hy hy'
  let a := (mark h b.meas i).single g l
  have hh : Stripe.col a.center y ≤ ∫ x, (Ioi (σ l)).indicator (1:I→ℝ) x := by
    refine integral_mono_ae (a.bc.bd.comp (measurable_id.prodMk measurable_const)).int
      ((integrable_const 1).indicator measurableSet_Ioi) ?_
    filter_upwards [hy,volume.ae_ne (σ l),volume.ae_ne (lowerCut g)] with x hx hxl hxq
    rcases lt_or_gt_of_ne hxl with hl|hl
    · rw [indicator_of_notMem (show x∉Ioi (σ l) from hl.not_gt)]
      change Marker.setTo (J g l ×ˢ zone g l) 0 (mark h b.meas i).center (x,y) ≤ 0
      rcases lt_or_gt_of_ne hxq with hq|hq
      · rw [Marker.keep (show (x,y)∉J g l ×ˢ zone g l from fun h => hq.not_gt h.1.1)]
        exact le_of_eq (W_false (hx hq hiq))
      rw [Marker.put (show (x,y)∈J g l ×ˢ zone g l from ⟨⟨hq,hl⟩,hy'⟩)]
    rw [indicator_of_mem (show x∈Ioi (σ l) from hl)]
    rcases a.bc.bit (x,y) with e|e <;> simp [e]
  rwa [integral_indicator_one measurableSet_Ioi,ResetData.length,unitInterval.coe_symm_eq,sub_sub_cancel] at hh

lemma col_right : ∀ᵐ i, σ (firstLow f) < i → ∀ᵐ y, y∈J g l →
    1-q g ≤ Stripe.col ((mark h b.meas i).single g l).right y := by
  filter_upwards [ae_rev (ae_before (b.upper_pin c))] with i hi hiq
  filter_upwards [hi] with y hy hy'
  let a := (mark h b.meas i).single g l
  have hh : (∫ x, (Ioi (lowerCut g)).indicator (1:I→ℝ) x) ≤ Stripe.col a.right y := by
    refine integral_mono_ae ((integrable_const 1).indicator measurableSet_Ioi)
      (a.br.bd.comp (measurable_id.prodMk measurable_const)).int ?_
    filter_upwards [hy,volume.ae_ne (σ l)] with x hx hxl
    by_cases hq : x∈Ioi (lowerCut g)
    · rw [indicator_of_mem hq]
      change 1 ≤ Marker.setTo (J g l ×ˢ J g l) 1 (mark h b.meas i).right (x,y)
      rcases lt_or_gt_of_ne hxl with hl|hl
      · rw [Marker.put (show (x,y)∈J g l ×ˢ J g l from ⟨⟨hq,hl⟩,hy'⟩)]
      rw [Marker.keep (show (x,y)∉J g l ×ˢ J g l from fun h => hl.not_gt h.1.2)]
      exact le_of_eq (W_true (hx hl hy'.1 hy'.2 (upper c hiq))).symm
    rw [indicator_of_notMem hq]
    rcases a.br.bit (x,y) with e|e <;> simp [e]
  rwa [integral_indicator_one measurableSet_Ioi,ResetData.length] at hh

end ShellLimit

theorem ready (c : Endpoint f g e X s m) (b : Prefix f g h l p) :
    ∀ᵐ i, σ (firstLow f) < i → i<σ l → (mark h b.meas i).Ready g l := by
  filter_upwards [ShellLimit.col_center c b,ShellLimit.col_right c b,
    ShellLimit.old_center c b,ShellLimit.old_left c b,band_left c b] with i hc hr hc' hl' hb hi hi'
  exact ⟨hc hi,hr hi,(hc' hi hi').mono fun _ hv h => (hv h).le,
    (hl' hi hi').mono fun _ hv h => (hv h).le,(hb hi hi').mono fun _ hv h => (hv h).le⟩

#print axioms ready

end Colouring.Continuum.Strip
