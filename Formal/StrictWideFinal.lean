module

public import StrictWideCost

@[expose] public section


/-! W04. At each higher center, all lower columns pay the same strict sign. -/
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

variable (d:Margins g l) (wide:Wide g l)
include a b c d wide

theorem wide_sign : ∀ᵐ v:T,v.1∈J g l → v.2.1∈J g l → v.2.2∈J g l ∪ Strip.band g →
    N h v.1 v.2.1 < q g → h v=true := by
  have hn := c.blocks.out_flat a
  rw [OneFlat.end_cut a b] at hn
  have hs : ∀ᵐ v:T,v.1∈leftSet g l → v.2.1∈J g l → v.2.2∈J g l ∪ Strip.band g →
      N h v.1 v.2.1<q g → h v=true := by
    filter_upwards [at_first (low_pin a b c d wide),weak_bit c.blocks.meas c.blocks.opt,
      measurePreserving_snd.quasiMeasurePreserving.ae hn] with v hv hw hu hx hy hz ht
    have he : D h v.2.1 v.2.2 ≤ 1-t g := hu (hz.elim (fun h => a.term.sel.orient.trans_lt h.1) And.left)
    have hl := c.pos
    change 0<1-(l:ℝ)-(1-t g) at hl
    by_contra h'
    linarith only [hv hx hy ht,hw.2 h',hl,he]
  filter_upwards [hs,at_first (pair_data a b c),weak_bit c.blocks.meas c.blocks.opt,
    measurePreserving_snd.quasiMeasurePreserving.ae (ae_before hs),
    measurePreserving_snd.quasiMeasurePreserving.ae (high_arm a b c),
    measurePreserving_snd.quasiMeasurePreserving.ae (high_out_cap a b c),
    measurePreserving_snd.quasiMeasurePreserving.ae
      (measurePreserving_fst.quasiMeasurePreserving.ae (ae_rev (pair_data a b c)))]
    with v hv hh hw he hp hd ha hx hy hz ht
  by_cases hu:v.1∈leftSet g l
  · exact hv hu hy hz ht
  have h₀ : q g<N h v.2.1 v.2.2 := by
    apply hp hy hz
    filter_upwards [he,ha] with x he hh' h'
    apply he h' hy hz
    have hu' : v.1≤x := le_of_not_gt fun h => hu ⟨hx,h'.2.trans (show (x:ℝ)<v.1 from h)⟩
    rw [(hh hx hy).inc_eq] at ht
    rw [(hh' h'.1 hy).inc_eq]
    exact (sub_le_sub_left (antitone_missing a.flat.meas a.flat.alt l v.2.1 hu') _).trans_lt ht
  by_contra h'
  linarith only [hd hy hz h₀,hw.2 h',ht]

theorem wide_forward : Forward g h l (height g l+Large.gap g) := by
  filter_upwards [residual_in a c,measurePreserving_snd.quasiMeasurePreserving.ae
    (ae_after (wide_sign a b c d wide))] with v hv hw hx hy hz hn
  filter_upwards [hw] with z h h'
  apply h hy hz h'
  have hb : (σ l:ℝ)-(height g l+Large.gap g) < v.1 := hx.2
  rw [Mark.height_gap,unitInterval.coe_symm_eq] at hb
  linarith only [hb,hv hx.1 hy hz hn]

theorem wide_phase_of : Phase g h l (height g l+Large.gap g) :=
  ⟨border_margins a b c d,h_pos a c,le_rfl,wide_forward a b c d wide,wide_backward a b c,
    separate_margins a b c d (wide_forward a b c d wide) (wide_backward a b c)⟩

#print axioms wide_phase_of


end Colouring.Continuum.Residual.Arms
