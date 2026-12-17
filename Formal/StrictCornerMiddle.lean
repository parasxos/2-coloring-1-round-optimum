module

public import StrictCornerOuter

@[expose] public section


/-! W09. The intervening slot pays at least the fixed truncation. Equality holds with an initial endpoint. -/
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

def zval (h:Rule) (x y z:I) := 1-N h x z-D h z y
def zmark (h:Rule) (l x y:I) := ∫ z in Iio (σ l),zval h x y z
lemma zint (hh:Measurable h) (x y:I) : Integrable (zval h x y) volume :=
  ((integrable_const _).sub (((Hessian.N_bd hh).comp (measurable_const.prodMk measurable_id)).int)).sub
    (((Hessian.D_bd hh).comp (measurable_id.prodMk measurable_const)).int)
lemma z_of (_hh:Measurable h) {S:Set I} (hs:MeasurableSet S)
    (he:∀ᵐ z:I, h (x,z,y)=true ↔ z∈S) :
    Hessian.Z h x y = ∫ z in S,zval h x y z := by
  rw [←integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [he] with z hz
  by_cases hv:z∈S
  · rw [indicator_of_mem hv,W_true (hz.mpr hv),one_mul];rfl
  rw [indicator_of_notMem hv,W_false (mt hz.mp hv),zero_mul]

include a b c
theorem z_floor :
    ∀ᵐ v:Pair,zmark h l v.1 v.2 ≤ Hessian.Z h v.1 v.2 := by
  have hh := c.blocks.meas
  filter_upwards [center_fiber (weak_bit hh c.blocks.opt)] with v hv
  rw [zmark,←integral_indicator measurableSet_Iio]
  refine integral_mono_ae ((zint hh _ _).indicator measurableSet_Iio)
    ((((Collapse.bbits hh).comp (measurable_const.prodMk
      (measurable_id.prodMk measurable_const))).mul (((Bounded.const 1).sub
        ((Hessian.N_bd hh).comp (measurable_const.prodMk measurable_id))).sub
          ((Hessian.D_bd hh).comp (measurable_id.prodMk measurable_const)))).int) ?_
  filter_upwards [hv] with z hz
  by_cases hv:h (v.1,z,v.2)=true
  · rw [W_true hv,one_mul]
    by_cases hw:z∈Iio (σ l)
    · rw [indicator_of_mem hw];exact le_rfl
    rw [indicator_of_notMem hw]
    linarith only [hz.1 hv]
  rw [W_false hv,zero_mul]
  by_cases hw:z∈Iio (σ l)
  · rw [indicator_of_mem hw,zval]
    linarith only [hz.2 hv]
  rw [indicator_of_notMem hw]

include d in
theorem z_initial :
    ∀ᵐ v:Pair,v.1∈cradle g l → v.2∈cradle g l → v.1∈initial g l ∨ v.2∈initial g l →
      Hessian.Z h v.1 v.2=zmark h l v.1 v.2 := by
  filter_upwards [center_fiber (incoming_action a b c d),center_fiber (outgoing_action a b c d),
    center_fiber (at_first (out_region a b c d)),
    center_fiber (measurePreserving_snd.quasiMeasurePreserving.ae (in_region a b c d)),
    center_fiber (Pins.outer a b c),center_fiber c.blocks.cube,
    center_fiber (measurePreserving_snd.quasiMeasurePreserving.ae
      (measurePreserving_fst.quasiMeasurePreserving.ae c.blocks.blocks.interior))] with v hv hw ho hi hp hc hg hx hy he
  refine z_of c.blocks.meas measurableSet_Iio ?_
  have hq := (child_gap a c.blocks).1
  filter_upwards [hv,hw,ho,hi,hp,hc,hg,zone g l] with z hv hw ho hi hp hc hg hz
  rcases hz with hh|hh|hh|hh
  · have hl := hh.trans_le a.term.sel.orient
    exact iff_of_true (hp.high hl hy.1.1.1) (hl.trans hq)
  · exact iff_of_true (hp.high hh.2 hy.1.1.1) (hh.2.trans hq)
  · refine iff_of_true (by_contra ?_) hh.2
    intro ht
    rcases he with h|h
    · exact (hi hh hy.1.1 ((hv h hh hy.1.1).mp ht)).2 hy.2
    exact (ho hx.1.1 hh ((hw hx.1.1 hh h).mp ht)).1 hx.1
  have hu := hg hh
  exact iff_of_false ((hc hx.1.1.1 (hq.trans hh) hy.1.1.1 (.inr (.inl hh))).mpr
    ⟨hh,hx.1.1.2.trans (hh.trans hu.2.2.1),hy.1.1.2.trans_le hu.1⟩) hh.not_gt

#print axioms z_initial
#print axioms z_floor


end Colouring.Continuum.Residual.Arms
