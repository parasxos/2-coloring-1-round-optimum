module

public import StrictLiftAccept

@[expose] public section


/-! W11–W18. Pinning both endpoint interfaces fixes the complete rows at an initial input. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Lift
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)

open WeightedLayer (selected Pinned)
structure State (f:Rule) (r:I) : Prop where
  meas : Measurable f
  alt : Alternating f
  sign : OneAtTies (1-(r:ℝ)) f
  pin : Pinned f r
  rev : Pinned (flipOuter f) r
  pos : 0<r
  left : r<lowerCut f
  right : r<lowerCut (flipOuter f)

variable (d:State f r)
include d
theorem State.flip : State (flipOuter f) r :=
  ⟨flipOuter_meas d.meas,flipOuter_alt d.alt,d.sign.flip,d.rev,d.pin,d.pos,d.right,d.left⟩

theorem State.none_left :
    ∀ᵐ p:Pair,N f p.1 p.2=1 → D f p.1 p.2=0 := by
  filter_upwards [d.sign.out_positive_le] with p hp h
  by_contra ht
  change (inDeg f p:ℝ)=1 at h
  linarith only [h,hp ht,show 0<(r:ℝ) from d.pos]

theorem State.nondegenerate :
    ∀ᵐ p:Pair, N f p.1 p.2=1 ↔ p.1<lowerCut f ∧ upperTrace f p.1<p.2 := by
  filter_upwards [d.none_left,d.sign.top_inverse d.meas d.alt,
    measurePreserving_snd.quasiMeasurePreserving.ae (volume.ae_ne (1:I)),
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut f)),
    Terminal.graph_null (upperTrace_mono d.alt).measurable] with p hn he hi hu hz
  constructor
  · intro h
    exact ⟨lt_of_le_of_ne ((le_lowerTrace_of_inDeg_one d.alt h).trans
      (lower_le_cut (lt_of_le_of_ne p.2.2.2 hi))) hu,
      lt_of_le_of_ne (le_of_outDeg_zero d.alt (hn h)) hz.symm⟩
  rintro ⟨h₁,h₂⟩
  exact (he (after_zero_above d.alt h₂ 0)).trans
    (by rw [show inverseTrace f p.1=0 from inverse_zero h₁,sub_zero])

theorem State.active :
    ∀ᵐ p:Pair,N f p.1 p.2=1 → p.1<lowerCut f ∧ lowerCut f<p.2 := by
  filter_upwards [d.nondegenerate,
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (0:I))] with p hp hx h
  obtain ⟨h₁,h₂⟩:=hp.mp h
  exact ⟨h₁,(lowerCut_le_upperTrace f (lt_of_le_of_ne p.1.2.1 hx.symm)).trans_lt h₂⟩

theorem State.pinned :
    ∀ᵐ v:T,v.1<r → (f v=true ↔ N f v.2.1 v.2.2=1) := by
  filter_upwards [d.pin,pair_bits d.meas] with v hv hb hx
  exact ⟨hv hx,hb.1⟩

theorem State.rows :
    ∀ᵐ p:Pair,p.1<r → D f p.1 p.2=Action.row (selected f) p.2 := by
  filter_upwards [ae_after d.pinned] with p hp hx
  apply measureReal_congr
  filter_upwards [hp] with x hh
  exact hh hx

theorem State.row_value :
    ∀ᵐ x:I,x<lowerCut f → Action.row (selected f) x=1-q f-WeightedLayer.rise f x := by
  filter_upwards [WeightedLayer.select_row d.alt d.sign d.pos] with x hx h'
  rw [hx h',tailWidth,WeightedLayer.rise];ring

#print axioms State.nondegenerate
#print axioms State.rows

end Colouring.Continuum.Residual.Arms.Lift
