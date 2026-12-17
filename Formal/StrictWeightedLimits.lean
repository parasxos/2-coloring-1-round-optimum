module

public import StrictWeightedWidths

@[expose] public section


/-! W08. Both tail caps in normalized residual coordinates. -/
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

include a b c
theorem width_left (hr:Strip.L g l*q (residual g l)=β g l) :
    ∀ᵐ x:I,lowerCut (residual g l)<x →
      Strip.L g l*tailWidth (residual g l) x≤afterCap g l := by
  have hq := (child_gap a c.blocks).1
  filter_upwards [ι_mem hq,ι_ae hq (cap_post a b c)] with x hx hw he
  rw [←post_eq hq a.flat.meas a.flat.alt]
  exact hw ⟨hx,fun hz => he.not_gt ((ι_H hq hr hx).mp hz)⟩

theorem width_right (hr:Strip.L g l*t (residual g l)=α g l) :
    ∀ᵐ x:I,lowerCut (flipOuter (residual g l))<x →
      Strip.L g l*tailWidth (flipOuter (residual g l)) x≤beforeCap g l := by
  have hq := (child_gap a c.blocks).1
  filter_upwards [ι_mem hq,ι_ae hq (cap_pre a b c)] with x hx hw he
  rw [←pre_eq hq a.flat.meas a.flat.alt]
  exact hw ⟨hx,fun hz => he.not_gt ((ι_H hq hr hx).mp hz)⟩

#print axioms width_left
#print axioms width_right


end Colouring.Continuum.Residual.Arms
