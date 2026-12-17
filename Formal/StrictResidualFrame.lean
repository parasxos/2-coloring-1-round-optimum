module

public import StrictResidualCorner

@[expose] public section


/-! R09. The unscaled stopping prefix and inequalities at its first residual shell. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (hl : edge g<σ l)


def target (f g : Rule) := u g*bCut f*(Large.gap g-bCut f)
def prod (g : Rule) (l:I) :=
  (α g l-height g l)*(β g l-height g l-Large.gap g)*(u g-α g l-β g l)

structure Frame (f g h : Rule) (l:I) (p:Blocks) (n:ℕ) : Prop where
  blocks : Prefix f g h l p
  pure : area f=0
  gap : Large.gap g≤0.08
  ratio : 3*Large.gap g<u g
  width : bCut f<Large.gap g
  pos : 0<height g l
  slight : height g l<u g/8
  count : 3≤n
  depth : (l:ℝ)=n*bCut f
  rows_pos : 0<rows g l
  left : height g l<α g l
  right : height g l+Large.gap g<β g l
  longer : 0.068*u g ≤ height g l → height g l+Large.gap g≤α g l
  total : α g l+β g l<u g
  reward : 0<target f g
  floor : target f g ≤ shell f g l
  bound : shell f g l+u g*height g l*(height g l+Large.gap g) ≤ prod g l
  cube : 27*(shell f g l+u g*height g l*(height g l+Large.gap g)) ≤
    (u g-2*height g l-Large.gap g)^3

include a
lemma u_range : 0.254<u g ∧ u g <0.419 := by
  rw [a.u_eq]
  have v := a.active.proj.budgets a.active.sel
  exact Sharp.product_component v.up (add_pos v.tp v.bpo) (sub_pos.mpr v.bq)
    (by linarith only [v.sum]) (v.kv.trans_le v.charge)

include b
lemma spanned (ha : area f=0) : bCut f<Large.gap g := by
  have he := OneFlat.effective_width a b
  rw [ha,zero_div,sub_zero] at he
  rw [Large.gap,a.q_eq,a.t_eq]
  exact he

lemma target_pos (ha : area f=0) : 0<target f g :=
  mul_pos (mul_pos (upos a.term.sel) a.active.bpos) (sub_pos.mpr (spanned a b ha))

include hl
lemma shell_floor (ha : area f=0) (c : Prefix f g h l p) : target f g ≤ shell f g l := by
  have he := trace_floor a b c ((unitInterval.symm_lt_symm.mp hl).trans_eq a.right)
  rw [ha,sub_zero] at he
  unfold shell target Large.gap
  linarith only [he]

#print axioms shell_floor


end Colouring.Continuum.Residual
