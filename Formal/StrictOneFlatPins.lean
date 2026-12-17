module

public import StrictOneFlat

@[expose] public section


/-! A11. The two exterior rank strips and their exact integrated prices. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.OneFlat
open ZPlateau Hessian Strip
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))


include a b
lemma upper_fill : ∀ᵐ w:I, edge g < w → ∀ ξ:I, ξ < lowerCut g → ∀ z:I, 0<z →
    g (z,ξ,w)=true := by
  let c := flat a b
  have he := unitInterval.measurePreserving_symm.quasiMeasurePreserving.ae
    (ae_fwd (zero_saturates c.meas c.alt c.opt))
  filter_upwards [he] with w hw he ξ hξ z hz
  obtain ⟨x,hx,hx',hs⟩ := regular_between (show 0≤(0:ℝ) from le_rfl) (lt_min (show (0:ℝ)<z from hz) (qpos a.term.sel)) (min_le_of_left_le z.2.2) hw
  obtain ⟨hxz,hxq⟩ := lt_min_iff.mp (show x < min z (lowerCut g) from hx')
  have hu : threshold g (x,w) = upperTrace g x := by
    simpa using hs (c.low_zero (unitInterval.symm_lt_comm.mp he) hxq)
  exact Bool.le_iff_imp.mp (c.alt hxz.le le_rfl le_rfl)
    (bit_of_lt c.alt ((hξ.trans_le (lowerCut_le_upperTrace _ hx)).trans_eq hu.symm))

lemma price_mass (hw : edge g≤w) : (∫ y in Ioo (lowerCut g) w, exc g y) = area f := by
  have c := flat a b
  have he : (∫ y in Ioo w 1, exc g y) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero (fun y hy => exc_off c (hw.trans hy.1.le))
  rw [← a.area_left,← all_exc c.meas c.alt c.opt,
    split_interval (c:=1) (exc_int g) ((left_core a.term.sel).le.trans hw) w.2.2,he,add_zero]

lemma vanish : ∀ᵐ x:I, edge g < x → ∀ y:I, y<1 → P₁ g x y=0 := by
  filter_upwards [P₁_bound a] with x hx h y hy
  exact le_antisymm ((hx y hy).trans_eq (exc_off (flat a b) h.le))
    (integral_nonneg (fun _ => (bits_bounds g _).1))

lemma low_fill : ∀ᵐ v:T, lowerCut (flipOuter g)<v.1 → v.2.1<lowerCut (flipOuter g) →
    g v=true := by
  filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae
    (measurePreserving_snd.quasiMeasurePreserving.ae (volume.ae_ne (0:I)))]
    with v he hx hi
  exact (flat a b).flip.low_full (lt_of_le_of_ne v.2.2.2.1 he.symm) hi hx

#print axioms upper_fill
#print axioms price_mass

end Colouring.Continuum.OneFlat
