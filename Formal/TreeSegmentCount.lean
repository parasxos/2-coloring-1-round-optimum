module

public import TreeSegmentOuter

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large Hessian
open WeightedLayer (Guard Stable plateauRank plateauLength TerminalData)
open Collapse (Bounded bbits)
open Colouring.Tree (weight)
variable {f g h k : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)
variable {v w : I → ℝ} {τ:ℝ}

namespace Ready
variable (d:Ready f r)

variable {x y : I}
include d
lemma mass_high (hx:HighAt f x) :
    (∫ z,D f z x)=plateauLength f*plateauLength (flipOuter f) := by
  let S:= Ioi (plateauRank f) ×ˢ Ioi (plateauRank (flipOuter f))
  have hi : Integrable (fun p:Pair=>W f p.1 x p.2) (volume.prod volume) :=
    ((Collapse.bbits d.fit.meas).comp
      (show Measurable (fun p:Pair=>(p.1,x,p.2)) by fun_prop)).int
  simp_rw [←D_integral d.fit.meas]
  rw [←integral_prod (fun p:Pair=>W f p.1 x p.2) hi]
  have hs : volume.real S=plateauLength f*plateauLength (flipOuter f) := by
    rw [show S=Ioi (plateauRank f) ×ˢ Ioi (plateauRank (flipOuter f)) from rfl,
      Tree.vprod,WeightedLayer.length,WeightedLayer.length]
  rw [←Measure.volume_eq_prod,←hs,←integral_indicator_one (show MeasurableSet S from
    measurableSet_Ioi.prod measurableSet_Ioi)]
  apply integral_congr_ae
  filter_upwards [hx.center,d.fit.plateau] with v hv hp
  have he:f (v.1,x,v.2)=true ↔ v∈S:=hv.trans hp
  by_cases hc:v∈S
  · rw [W_one (he.mpr hc),indicator_of_mem hc];rfl
  rw [W_zero (mt he.mp hc),indicator_of_notMem hc]

lemma high_actions :
    ∀ᵐ p:Pair,plateauRank (flipOuter f)<p.1 → plateauRank (flipOuter f)<p.2 →
    (∀ᵐ z,f (p.1,p.2,z)=true ↔ highRank (flipOuter f)<z) ∧
    (∀ᵐ z,flipOuter f (p.2,p.1,z)=true ↔ highRank f<z) ∧ (∀ᵐ z,f (p.1,z,p.2)=true) := by
  have mp : MeasurePreserving (fun v:T=>(v.1,v.2.2)) volume volume :=
    (MeasurePreserving.id volume).prod measurePreserving_snd
  have hp := mp.quasiMeasurePreserving.ae d.fit.plateau
  filter_upwards [ae_before d.bitC,ae_after d.bitC,ae_before hp,ae_after hp,d.fit.plateau]
    with v hv hw hi hj he h₁ h₂
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hw,hj] with z hz ht
    rw [d.high_eq']
    exact (hz h₂).trans (ht.trans (and_iff_right (d.order.trans h₁)))
  · filter_upwards [hv,hi] with z hz ht
    rw [d.high_eq]
    exact (hz h₁).trans (ht.trans (and_iff_left h₂))
  filter_upwards [volume.ae_ne (1:I)] with z hz
  exact bit_of_lt d.fit.alt ((show z<1 from lt_of_le_of_ne z.2.2 hz).trans_eq
    (he.mpr ⟨d.order.trans h₁,h₂⟩).symm)

lemma hh_count :
    ∀ᵐ p:Pair,plateauRank (flipOuter f)<p.1 → plateauRank (flipOuter f)<p.2 →
    Lift.self f r p= terminalCost f-(r:ℝ)*(aCut f+bCut f+1) := by
  filter_upwards [d.high_actions,measurePreserving_fst.quasiMeasurePreserving.ae d.regular,
    measurePreserving_snd.quasiMeasurePreserving.ae d.regular] with p hp hx hy l h
  have hf:=d.fit.meas
  obtain ⟨hD,hN,hc⟩:=hp l h
  have hn : N f p.1 p.2 = aCut f := degree_tail (flipOuter_meas hf) hN
  have hd : D f p.1 p.2 = bCut f := degree_tail hf hD
  have he : Hessian.charge (flipOuter f) p.2 p.1 = (aCut f)^2 + upperExtra f :=
    high_charge (f:=flipOuter f) (hx l).1 (flipOuter_meas hf) (flipOuter_alt d.fit.alt) hN
  have ht:Lift.center f p=1:=by
    unfold Lift.center
    rw [integral_congr_ae (g:=fun _=>1) (hc.mono fun _ h=>W_one h),integral_const,probReal_univ,one_smul]
  rw [Lift.self,Lift.kernel_eq hf,F₂,K,hd,hn,he,ht,high_charge (hy h).2 hf d.fit.alt hD,
    high_Z hf hc,d.high_outer (hx l).2 (hy h).1,high_mean hf (hx l).1 (hx l).2,
    d.mass_high (hx l).1,d.mass_high (hy h).1,terminalCost]
  ring

#print axioms hh_count
end Ready

end Colouring.Continuum.Residual.Arms.Swap
