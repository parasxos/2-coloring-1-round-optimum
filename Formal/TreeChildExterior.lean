module

public import TreeEulerResponse
public import StrictEulerSlack

@[expose] public section


/-! W03. A false bit at an exterior residual rank in the initial interval
forces the neighboring window to be true. The larger interface interval
will require a separate argument. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large Hessian
open ResetData (inc outSet length)
variable {f g h : Rule} {e X s m l : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

def Forward (g h : Rule) (l : I) (r : ℝ) :=
  ∀ᵐ v:T, v.1∈H g l r → v.2.1∈J g l → v.2.2∈J g l → h v≠true →
    ∀ᵐ z:I, z∈ J g l ∪ Strip.band g → h (v.2.1,v.2.2,z)=true

def Backward (g h : Rule) (l : I) (r : ℝ) :=
  ∀ᵐ v:T, v.1∈J g l → v.2.1∈J g l → v.2.2∈H g l r → h v≠true →
    ∀ᵐ z:I, z∈ J g l → h (z,v.1,v.2.1)=true

include a c
lemma residual_in : ∀ᵐ v:T, v.1∈J g l → v.2.1∈J g l → v.2.2∈J g l → h v≠true →
    N h v.2.1 v.2.2 ≤ 1-(v.1:ℝ) := by
  filter_upwards [c.blocks.residual,measurePreserving_snd.quasiMeasurePreserving.ae
    (ae_before c.blocks.residual)] with v hv hv' hx hy hz hn
  rw [← length]
  apply len_ae
  filter_upwards [hv'] with z hz' he
  exact lt_of_not_ge fun h' => hn ((hv hx.2 hy.2 hz.2).trans
    (Bool.le_iff_imp.mp (a.flat.alt h' le_rfl le_rfl)
    ((hz' (h'.trans_lt hx.2) hy.2 hz.2).symm.trans he)))

lemma residual_out : ∀ᵐ v:T, v.1∈J g l → v.2.1∈J g l → v.2.2∈J g l → h v≠true →
    D h v.1 v.2.1 ≤ 1-(v.2.2:ℝ) := by
  have mp : MeasurePreserving (fun v:T => (v.1,v.2.1)) volume volume :=
    measurePreserving_fst.comp PairStep.outward_mp.symm
  filter_upwards [c.blocks.residual, mp.quasiMeasurePreserving.ae
    (ae_after c.blocks.residual)] with v hv hv' hx hy hz hn
  rw [← length]
  apply len_ae
  filter_upwards [hv'] with z hz' he
  exact lt_of_not_ge fun h' => hn ((hv hx.2 hy.2 hz.2).trans
    (Bool.le_iff_imp.mp (a.flat.alt le_rfl le_rfl h')
    ((hz' hx.2 hy.2 (h'.trans_lt hz.2)).symm.trans he)))

include a b c
theorem next : Forward g h l (height g l) := by
  have hd : ∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l ∪ Strip.band g → D h v.1 v.2 ≤ 1-t g := by
    filter_upwards [pair_data a b c,(Mark.pins a b c).through] with v hv ht hx hy
    rcases hy with hy|hy
    · exact (hv hx hy).out_upper.trans (sub_le_self _
        (integral_nonneg (fun z => sub_nonneg.mpr (bits_bounds g (v.1,v.2,z)).2)))
    rw [ht (a.term.sel.orient.trans_lt hx.1) hy]
    have hm := (Mark.outX_bounds g c.blocks.meas a.term.sel v).2
    unfold Large.gap at hm
    linarith only [hm]
  filter_upwards [residual_in a c,measurePreserving_snd.quasiMeasurePreserving.ae
    (ae_after (weak_bit c.blocks.meas c.blocks.opt)),measurePreserving_snd.quasiMeasurePreserving.ae
    (ae_after (measurePreserving_snd.quasiMeasurePreserving.ae hd))] with v hv hw hd hx hy hz hn
  filter_upwards [hw,hd] with z hw hd h'
  by_contra ht
  have hb : (σ l:ℝ)-((σ l:ℝ)-(1-t g)) < v.1 := hx.2
  linarith only [hb,hv hx.1 hy hz hn,hw.2 ht,hd hz h']

theorem prev : Backward g h l (height g l) := by
  have hd : ∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l → N h v.1 v.2 ≤ 1-q g := by
    filter_upwards [pair_data a b c] with v hv hx hy
    rw [(hv hx hy).inc_eq]
    exact sub_le_self _ (integral_nonneg (fun z => sub_nonneg.mpr (bits_bounds g (z,v.1,v.2)).2))
  have mp : MeasurePreserving (fun v:T => (v.1,v.2.1)) volume volume :=
    measurePreserving_fst.comp PairStep.outward_mp.symm
  filter_upwards [residual_out a c,mp.quasiMeasurePreserving.ae
    (ae_before (weak_bit c.blocks.meas c.blocks.opt)),mp.quasiMeasurePreserving.ae
    (ae_before (mp.quasiMeasurePreserving.ae hd))] with v hv hw hd hx hy hz hn
  filter_upwards [hw,hd] with z hw hd h'
  by_contra ht
  have hb : (σ l:ℝ)-((σ l:ℝ)-(1-t g)) < v.2.2 := hz.2
  linarith only [hb,hv hx hy hz.1 hn,hw.2 ht,hd h' hx,show t g≤q g from a.term.sel.orient]

#print axioms next
#print axioms prev
end Colouring.Continuum.Residual.Arms
