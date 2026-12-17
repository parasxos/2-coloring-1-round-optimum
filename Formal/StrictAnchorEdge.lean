module

public import StrictCornerFinal

@[expose] public section


/-! W00. An initial endpoint pins the opposite action without any width restriction. -/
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

include a b c d
theorem arm_reflect :
    ∀ᵐ v:Pair,
      (v.1∈rightSet g l → v.2∈initial g l →
        inc h v.1 v.2=ᵐ[volume]offerIn g l v.1 ∧ N h v.1 v.2=1-q g-kLength g l v.1) ∧
      (v.1∈initial g l → v.2∈leftSet g l →
        outSet h v.1 v.2=ᵐ[volume]offerOut g l v.2 ∧ D h v.1 v.2=1-q g-P₀ g l v.2) := by
  have ht := trace_table a b c d.phase
  filter_upwards [ae_before ht,ae_after ht] with v hi ho
  constructor
  · intro hx hy
    have he : inc h v.1 v.2=ᵐ[volume]offerIn g l v.1 := by
      filter_upwards [hi,volume.ae_ne (lowerCut g)] with z hz hn
      have hh := hz.right hx hy
      change h (z,v)=true ↔ lowerCut g<z ∧ ¬(z∈J g l ∧ outDeg g (z,v.1)≤l)
      rcases hn.lt_or_gt with h|h
      · exact iff_of_false (hh.mpr (.inr h)) (fun e => h.not_gt e.1)
      rw [and_iff_right h]
      simp only [or_iff_left h.not_gt] at hh
      exact not_iff_not.mp (hh.trans not_not.symm)
    refine ⟨he,?_⟩
    change volume.real (inc h v.1 v.2)=_
    rw [measureReal_congr he,offerIn,measureReal_sdiff (μ:=volume) (show specIn g l v.1⊆high g
      from fun _ h => h.1.1) (specIn_meas a.flat.meas ..),specIn_mass a.flat.meas]
    exact congrArg (· - kLength g l v.1) (length (lowerCut g))
  intro hx hy
  have he : outSet h v.1 v.2=ᵐ[volume]offerOut g l v.2 := by
    filter_upwards [ho,volume.ae_ne (lowerCut g)] with z hz hn
    have hh := hz.left hx hy
    change h (v.1,v.2,z)=true ↔ lowerCut g<z ∧ ¬(z∈J g l ∧ inDeg g (v.2,z)≤l)
    rcases hn.lt_or_gt with h|h
    · exact iff_of_false (hh.mpr (.inr h)) (fun e => h.not_gt e.1)
    rw [and_iff_right h]
    simp only [or_iff_left h.not_gt] at hh
    exact not_iff_not.mp (hh.trans not_not.symm)
  refine ⟨he,?_⟩
  change volume.real (outSet h v.1 v.2)=_
  rw [measureReal_congr he,offerOut,measureReal_sdiff (μ:=volume) (show specOut g l v.2⊆high g
    from fun _ h => h.1.1) (specOut_meas a.flat.meas ..),specOut_mass a.flat.meas]
  exact congrArg (· - P₀ g l v.2) (length (lowerCut g))

#print axioms arm_reflect


end Colouring.Continuum.Residual.Arms
