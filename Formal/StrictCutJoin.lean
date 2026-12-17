module

public import StrictCutStrong

@[expose] public section


/-! E06 and P02. The full common scalar input for a selected rule. -/
open Set MeasureTheory
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Intermediate
open ZPlateau Removal
variable {f : Rule} {k : ℝ} {w : I}

theorem Budget.scalar (a : Budget f k) (c : Crossing f w) :
    Sharp.CutBudget ((1-k)/2) (t f) (q f) w (W₀ f) (T₀ f) (area f) (area (flipOuter f))
      (area f-overflow f) (volume.real (traceStrip f w)) (directed k w) :=
  ⟨a.range.low,a.unequal,a.range.high,a.binary.bounds.2.le,by linarith only [a.binary.upper],
    c.lo,c.hi,a.Wpos,a.Tpos,a.Bpos,measureReal_nonneg,sub_le_self _ (overflow_pos _),
    a.area_upper,a.total,a.bound,directed_bound a.binary w,fun _ => a.zeroB,a.zero c,
    a.interior c,a.midB c,fun _ => a.midA c,a.ordinary c,a.strong c⟩

#print axioms Budget.scalar
end Colouring.Continuum.Intermediate
