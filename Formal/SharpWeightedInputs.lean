module

public import SharpWeightedRevenue
public import SharpSupportParent
public import StrictWeightedBudget

@[expose] public section


/-! W08. Normalize both arms and both deficits by the same parent
length. The two inequalities from the new-rank and deletion trials
are retained separately. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large
variable {f g h : Rule} {e X s m l : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)


abbrev z (g:Rule) := Large.gap g/u g
abbrev y (g:Rule) (l:I) := height g l/u g
abbrev mid (g:Rule) (l:I) := y g l+z g/2
abbrev leftWidth (g:Rule) (l:I) := i₀ g l/u g
abbrev rightWidth (g:Rule) (l:I) := j₀ g l/u g
abbrev costA (g:Rule) (l:I) := A₀ g l/(u g)^2
abbrev costB (g:Rule) (l:I) := B₀ g l/(u g)^2
abbrev eCost (f g:Rule) := bCut f/u g
abbrev shellCost (f g:Rule) (l:I) :=
  leftWidth g l*rightWidth g l*(1-2*mid g l-leftWidth g l-rightWidth g l)-
    y g l*(y g l+z g)-eCost f g*(z g-eCost f g)

lemma first_normal :
    leftWidth g l+y g l=α g l/u g := by
  unfold leftWidth y i₀
  rw [←add_div,sub_add_cancel]

lemma second_normal :
    rightWidth g l+y g l+z g=β g l/u g := by
  unfold rightWidth y z j₀
  rw [←add_div,←add_div]
  ring

include a b c
theorem caps : costA g l<0.05 ∧ costB g l<0.04 := by
  have ha := Mark.wide a b c
  have he := full_budget a b c (Mark.small_payment a b c)
  have hu := pow_pos (upos a.term.sel) 2
  constructor
  · have hh := (le_div_iff₀ (i_pos c)).mpr (by rw [mul_comm];exact he.2.1 :
      A₀ g l*i₀ g l ≤ W₀ g l 0.16)
    exact (div_lt_iff₀ hu).mpr (hh.trans_lt ha.Acap)
  have hh := (le_div_iff₀ (j_pos c)).mpr (by rw [mul_comm];exact he.2.2 :
    B₀ g l*j₀ g l ≤ W₀ g l 0.16)
  exact (div_lt_iff₀ hu).mpr (hh.trans_lt ha.Bcap)

theorem normalized_budget :
    let i := leftWidth g l
    let j := rightWidth g l
    let A := costA g l
    let B := costB g l
    let W := shellCost f g l
    i*A ≤ W ∧ j*B ≤ W ∧ (1-i-j)*(i*A+j*B)-A*B ≤ (1-i-j)*W := by
  have hu := upos a.term.sel
  have hz := Mark.gap_p a
  let S := bCut f*(Large.gap g-bCut f)/Large.gap g^2
  have hs : S*Large.gap g^2=bCut f*(Large.gap g-bCut f) :=
    div_mul_cancel₀ _ (pow_pos hz 2).ne'
  obtain ⟨hk,ha,hb⟩ := full_budget a b c hs.le
  have hw : shellCost f g l=W₀ g l S/(u g)^3 := by
    unfold shellCost leftWidth rightWidth mid y z eCost W₀ Euler.rawW i₀ j₀
    rw [hs]
    field_simp
    ring
  have he : 1-leftWidth g l-rightWidth g l=K₀ g l/u g := by
    unfold leftWidth rightWidth K₀ Euler.rawK i₀ j₀
    field_simp
    ring
  dsimp only
  rw [hw,he]
  unfold leftWidth rightWidth costA costB
  refine ⟨?_,?_,?_⟩
  · field_simp
    exact ha
  · field_simp
    exact hb
  field_simp
  linarith only [hk]

theorem normalized_euler :
    let j := rightWidth g l
    let h := y g l
    let d := z g
    (h+d)*((j+h+d)*(1+h-(j+h+d)+2*d)-costA g l)=
      Euler.exactPrice (1/u g) d h (eCost f g) := by
  have hu := upos a.term.sel
  have he := euler a b c
  dsimp only at he
  rw [price_normal,parent_N hu] at he
  dsimp only
  rw [second_normal]
  unfold Weighted.Parent.c parent at he
  dsimp only at he
  refine Eq.trans ?_ he
  unfold U costA y z
  rw [show cols g l=u g+height g l-β g l by rw [β,height_id];ring]
  field_simp
  <;> ring

def GuestTrial (f g h:Rule) (l:I) : Prop :=
  payoff g h l (guest g l)+bonus g l (guest g l) ≤ bound f g l

theorem normalized_exchange (htrial:GuestTrial f g h l) :
    let i := leftWidth g l
    let j := rightWidth g l
    let A := costA g l
    let B := costB g l
    let h := y g l
    let d := z g
    0≤(h+d)*((j+d-i)*(1-h-d-i-j)+B-A)-
      d*(A-1/4-2*(h+d)^2+(j+h+d-1/2-2*(h+d))^2)-
      ((1/u g-1-d)/2-h)*(d-eCost f g) := by
  have hu := upos a.term.sel
  refine (slack a b c htrial).trans_eq ?_
  have hL : (1/u g-1-z g)/2-y g l=(l:ℝ)/u g := by
    rw [← parent_N (f:=f) (h:=h) (l:=l) hu]
    change ((parent f g h l).N-1-(parent f g h l).z)/2-(parent f g h l).h=_
    unfold Weighted.Parent.N Weighted.Parent.q Weighted.Parent.t
    change (1+((l:ℝ)/u g+y g l)+((l:ℝ)/u g+y g l+z g)-1-z g)/2-y g l=_
    ring
  rw [hL,second_normal]
  unfold Weighted.Parent.slack Weighted.Parent.A Weighted.Parent.v
    Weighted.Parent.a Weighted.Parent.c parent
  dsimp only
  unfold eCost leftWidth rightWidth costA costB y z U V i₀ j₀
  rw [show cols g l=u g+height g l-β g l by rw [β,height_id];ring,
    show rows g l=u g+height g l-α g l by rw [α,height_id];ring]
  field_simp
  ring

#print axioms normalized_exchange
#print axioms normalized_budget
#print axioms normalized_euler
end Colouring.Continuum.Residual.Arms.Swap
