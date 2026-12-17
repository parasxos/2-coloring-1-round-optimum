module

public import StrictResetLayer
public import SharpStripData

@[expose] public section


/-! A09. Unchanged low decisions bound the outgoing price in both
parts of the ordered comparison. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
variable {f g h : Rule} {e X s m l : I} {p : Blocks}

private lemma degree_bound {v : ℝ} {w : I}
    (hh : ∀ᵐ a:T, v<(a.2.1:ℝ) → a.2.2 < w → h a ≠ true) :
    ∀ᵐ z : Pair, v < (z.2:ℝ) → D h z.1 z.2 ≤ 1 - (w:ℝ) := by
  have mp : MeasurePreserving (fun p : Pair × I => (p.1.1,p.1.2,p.2)) volume volume :=
    volume_preserving_prodAssoc
  have he := mp.quasiMeasurePreserving.ae hh
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he] with z hz hv
  have hi : {x | h (z.1,z.2,x) = true} ≤ᵐ[volume] Ici w := by
    filter_upwards [hz] with x hx hx'
    exact le_of_not_gt fun h' => hx hv h' hx'
  have e := len_ae hi
  rwa [measureReal_def volume (Ici w),unitInterval.volume_Ici,
    ENNReal.toReal_ofReal (sub_nonneg.mpr w.2.2)] at e

namespace Prefix
variable (b : Prefix f g h l p) (a : Endpoint f g e X s m)
include b a

private lemma low_section {v : ℝ} {w : I} (hw : w≤lowerCut (flipOuter g))
    (hcap : ∀ᵐ x, x<w → (upperTrace (flipOuter g) x:ℝ) ≤ v) :
    ∀ᵐ z:T, v<(z.2.1:ℝ) → z.2.2 < w → h z ≠ true := by
  have mp : MeasurePreserving (fun z:T => z.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  filter_upwards [b.idle,measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (1:I)),
    mp.quasiMeasurePreserving.ae hcap] with z hz hn hc hv hu
  rw [hz (Or.inr (hu.trans_le hw))]
  intro h'
  have hh : z.2.1 ≤ upperTrace (flipOuter g) z.2.2 :=
    (threshold_of_bit a.flat.flip.alt (show flipOuter g (z.2.2,z.2.1,z.1) = true from h')).trans
      (threshold_le_upperTrace _ _ (lt_of_le_of_ne z.1.2.2 hn))
  exact hv.not_ge (le_trans hh (hc hu))

theorem low_out :
    ∀ᵐ z:T, t g+vm f < (z.2.1:ℝ) → z.2.2 < lowerCut (flipOuter g) → h z ≠ true := by
  refine b.low_section a le_rfl ?_
  filter_upwards [a.dual] with x hx hl
  rw [a.right] at hl
  rw [hx,a.t_eq]
  have hv := V_upper f hl
  unfold V at hv
  linarith only [hv]

theorem out_cap : ∀ᵐ z : Pair, t g+vm f < (z.2:ℝ) → D h z.1 z.2 ≤ 1 - t g :=
  degree_bound (b.low_out a)

theorem low_first :
    ∀ᵐ z:T, lowerCut (flipOuter g) < z.2.1 → z.2.2 < firstLow f → h z ≠ true := by
  apply b.low_section a a.firstLow_term.leR
  filter_upwards [a.firstLow_term.flat'] with x hx hl
  rw [hx hl]

theorem out_flat : ∀ᵐ z : Pair, lowerCut (flipOuter g) < z.2 →
    D h z.1 z.2 ≤ 1 - (firstLow f:ℝ) :=
  degree_bound (v:=(lowerCut (flipOuter g):ℝ)) (b.low_first a)

end Prefix
#print axioms Prefix.low_out
#print axioms Prefix.out_flat
end Colouring.Continuum.Strip
