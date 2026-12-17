module

public import StrictHingeFill

@[expose] public section


/-! W05. Both spectator actions hold at every center, including the complementary arms. -/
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

variable (d:Regime g h l)
include a b c d
theorem incoming_action : ∀ᵐ v:T,v.1∈initial g l → v.2.1∈J g l → v.2.2∈J g l →
    (h v ≠ true ↔ inDeg g v.2≤l) := by
  filter_upwards [run_in a c d,spectator_left a b c d.phase.toBorder d.phase.forward,
    c.blocks.residual] with v hr hv hh hi hx hy
  by_cases hu:v.2.1∈leftSet g l
  · exact hv hi hu hy
  have hw := hr hi ⟨hx,hu⟩ (.inl hy)
  exact iff_of_false (fun h => h hw) fun h =>
    cut_high (flipOuter_alt a.flat.alt) (x:=v.2.2) (y:=v.2.1) h hi.1.2
      ((hh hi.1.2 hx.2 hy.2).symm.trans hw)

theorem outgoing_action : ∀ᵐ v:T,v.1∈J g l → v.2.1∈J g l → v.2.2∈initial g l →
    (h v ≠ true ↔ outDeg g (v.1,v.2.1)≤l) := by
  filter_upwards [run_out a c d,spectator_right a b c d.phase.toBorder d.phase.backward,
    c.blocks.residual] with v hr hv hh hx hy hi
  by_cases hu:v.2.1∈rightSet g l
  · exact hv hx hu hi
  have hw := hr hx ⟨hy,hu⟩ hi
  exact iff_of_false (fun h => h hw) fun h =>
    cut_high a.flat.alt h hi.1.2 ((hh hx.2 hy.2 hi.1.2).symm.trans hw)

theorem in_region :
    ∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l → inDeg g v≤l →
      v.1∈leftSet g l ∧ v.2∉leftSet g l := by
  filter_upwards [ae_before (incoming_action a b c d),ae_before (run_in a c d)] with v hv hr hx hy h
  obtain ⟨i,hi,he,ht⟩ := initial_exists d.phase.pos d.phase.size (hv.and hr)
  have hz := (he hi hx hy).mpr h
  exact ⟨by_contra (fun e => hz (ht hi ⟨hx,e⟩ (.inl hy))),
    fun h' => (nA_strict a h').ne (sub_eq_zero.mpr (in_support a.flat.alt hx.2 hy h).2.symm).symm⟩

theorem out_region :
    ∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l → outDeg g v≤l →
      v.1∉rightSet g l ∧ v.2∈rightSet g l := by
  filter_upwards [ae_after (outgoing_action a b c d),ae_after (run_out a c d)] with v hv hr hx hy hh
  obtain ⟨i,hi,he,ht⟩ := initial_exists d.phase.pos d.phase.size (hv.and hr)
  have hz := (he hx hy hi).mpr hh
  exact ⟨fun h => (M_strict a h).ne (sub_eq_zero.mpr (out_support a.flat.alt hx hy.2 hh).2.symm).symm,
    by_contra (fun e => hz (ht hx ⟨hy,e⟩ hi))⟩

#print axioms in_region
#print axioms out_region


end Colouring.Continuum.Residual.Arms
