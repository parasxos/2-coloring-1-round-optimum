module

public import SharpChildSlice
public import SharpChildTransfer

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large WeightedLayer Localize.Child
variable {f g h : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

include a b c
theorem forward_caps (hn:volume (Action.hiC (residual g l))≠0)
    (hf:leftWidth g l-z g<projL g l) : forwardCaps g l := by
  have he := projected a b c hn
  have hp := parameters a b c
  have ht := ((projection_choice a b c he).resolve_right (fun h => hf.not_ge h.2)).2
  exact hp.forward_caps (he.shift (by linarith only [hp.fmin]) hp.jp hf ht hp.ga hp.gb
    (by linarith only [hp.kw_floor]))

theorem reverse_caps (hn:volume (Action.hiC (residual g l))≠0)
    (hf:rightWidth g l<projR g l) : reverseCaps g l := by
  have he := projected a b c hn
  have hp := parameters a b c
  have ht := ((projection_choice a b c he).resolve_left (fun h => hf.not_ge h.2)).2
  exact hp.reversed_caps (he.flip.shift hp.jp (by linarith only [hp.fmin]) hf ht hp.gb hp.ga
    (by rw [k,max_comm];linarith only [hp.kw_floor]))

def HasSegment (f:Rule) (r:I) := ∃δ Q:ℝ, Segment f r δ Q ∧ Q<1+(r:ℝ)-t f

theorem segments (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l)
    (hn:volume (Action.hiC (residual g l))≠0) :
    (forwardCaps g l ∧ HasSegment (residual g l) r) ∨
    (reverseCaps g l ∧ HasSegment (flipOuter (residual g l)) r) := by
  rcases projection_choice a b c (projected a b c hn) with hf|hf
  · have hx := forward_caps a b c hn hf.1
    exact .inl ⟨hx,forward_segment a b c hp hr hn hf.1 hx⟩
  have hx := reverse_caps a b c hn hf.1
  exact .inr ⟨hx,reverse_segment a b c hp hr hn hf.1 hx⟩

#print axioms forward_caps
#print axioms reverse_caps
#print axioms segments
end Colouring.Continuum.Residual.Arms.Swap
