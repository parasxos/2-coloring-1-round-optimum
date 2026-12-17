module

public import TreeMatchWidth
public import SharpMatchRaise
public import SharpMatchInitial

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large Colouring.Tree
open WeightedLayer (Guard Stable plateauLength)
variable {g h k:Rule} {r x y l β d w i j : I} {p:Blocks}

/-! K07. Every fresh interval uses a common positive strip width.
The first crossing of the target therefore takes finitely many steps. -/

def distance (g:Rule) (r:I) := max (coreD g) (coreK g r/8+2*coreD g/5)

def Advance (g:Rule) (r:I) : Prop :=
  ∀ {h l p}, Fresh g h r l p → distance g r<coreF g r-l →
    0<billTrace g r l-basePrice g r (σ l) →
    ∃ (β:I) (k:Rule), l<β ∧ Bare g k r β (p.push l β)

theorem advance (a:Source g r) (o:Stable g r) (ha:0<WeightedLayer.total g)
    (hp:0<plateauLength (flipOuter g)) (hstep:Advance g r)
    (c:Fresh g h r l p) :
    ∃ (k:Rule) (v:I) (b:Blocks), Fresh g k r v b ∧ coreF g r-v≤distance g r := by
  obtain ⟨n,hn⟩:=exists_nat_gt ((coreF g r-l)/plateauLength (flipOuter g))
  have he:coreF g r-l < n*plateauLength (flipOuter g):=(div_lt_iff₀ hp).mp hn
  clear hn
  induction n generalizing h l p with
  | zero =>
    push_cast at he
    linarith only [he,c.size]
  | succ n ih =>
    by_cases hw:coreF g r-l≤distance g r
    · exact ⟨h,l,p,c,hw⟩
    have hh:0<distance g r:=(sub_pos.mpr (show t g<q g from a.pins.order)).trans_le
      (le_max_left ..)
    have hu:=strict_width a c o ha hp
    have hx:=lower_trace a c o (by linarith only [hw,hh]) hp (by rw [mul_comm];exact hu)
    obtain ⟨β,k,hl,d⟩:=hstep c (lt_of_not_ge hw) hx
    have hd:=width_next a c o ha hp hl d
    push_cast at he
    exact ih (d.fresh (c.blocks.push hl hd)) (by linarith only [he,hd])

#print axioms advance
end Colouring.Continuum.Residual.Arms.Step
