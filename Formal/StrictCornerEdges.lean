module

public import StrictCornerMiddle

@[expose] public section


/-! W09. Absolute width caps give a contact neighborhood with no additional low bits. -/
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

def narrow (g:Rule) (l:I) := {x | x∈cradle g l ∧
  rightCost g l x<height g l ∧ leftCost g l x<height g l/2}
lemma cradle_meas (g:Rule) (l:I) : MeasurableSet (cradle g l) := (H_meas ..).inter (H_meas ..)
lemma narrow_meas (hg:Measurable g) (l:I) : MeasurableSet (narrow g l) :=
  (cradle_meas g l).inter ((measurableSet_lt (right_bd hg l).meas measurable_const).inter
    (measurableSet_lt (left_bd hg l).meas measurable_const))

include a b c
theorem arm_gaps :
    (∀ᵐ x:I,x∈rightSet g l → rightCost g l x≤K₀ g l-height g l/2) ∧
    (∀ᵐ y:I,y∈leftSet g l → leftCost g l y≤K₀ g l-height g l) := by
  constructor
  · filter_upwards [right_pair_cost a b c,right_arm a b c] with x he hh hx
    have hu : M g l x ≤ β g l := sub_nonneg.mp ((mass_row a c hx.1) ▸
      show 0≤∫ y in leftSet g l,centralTrace g l (x,y) from integral_nonneg (fun _ => (ind_box _ _).1))
    have ht : 2*(height g l+Large.gap g)<β g l := (border a b c).beta
    have hm := he hx.1
    have hl := (hh hx).1
    have hp : β g l-height g l-Large.gap g+height g l/2≤kLength g l x := by
      apply le_of_mul_le_mul_left _ (sub_pos.mpr hl)
      linarith only [hm,mul_le_mul_of_nonneg_left hu c.pos.le,
        mul_lt_mul_of_pos_left ht c.pos,sq_nonneg (height g l)]
    rw [rightCost,K₀,Euler.rawK,α,height_id]
    linarith only [hp]
  filter_upwards [left_pair_cost a b c,left_arm a b c] with y he hh hy
  have hu : nA g l y≤α g l := sub_nonneg.mp ((mass_col a c hy.1) ▸
    show 0≤∫ x in rightSet g l,centralTrace g l (x,y) from integral_nonneg (fun _ => (ind_box _ _).1))
  have hm := he hy.1
  have hl := (hh hy).1
  rw [max_eq_left (sub_nonneg.mpr hl.le)] at hm
  have hp : α g l≤P₀ g l y+Large.gap g := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hl)
    linarith only [hm,mul_le_mul_of_nonneg_left hu c.pos.le]
  rw [leftCost,K₀,Euler.rawK,β,height_id]
  linarith only [hp]

include d
theorem corner_true :
    ∀ᵐ v:T,v.1∈rightSet g l → v.2.1∈J g l → v.2.2∈leftSet g l →
      v.1∈narrow g l ∨ v.2.2∈narrow g l → h v=true := by
  have he := edges_cash a b c d.phase.toBorder
  filter_upwards [at_first he,measurePreserving_snd.quasiMeasurePreserving.ae he,
    measurePreserving_fst.quasiMeasurePreserving.ae (arm_gaps a b c).1,
    measurePreserving_snd.quasiMeasurePreserving.ae
      (measurePreserving_snd.quasiMeasurePreserving.ae (arm_gaps a b c).2),
    weak_bit c.blocks.meas c.blocks.opt] with v hv hw hi ho hh hx hy hz he
  have hl : rightCost g l v.1+leftCost g l v.2.2<K₀ g l := by
    rcases he with he|he
    · linarith only [he.2.1,ho hz]
    linarith only [he.2.2,hi hx]
  have h₁ := (hv hx.1 hy).1 hx
  have h₂ := (hw hy hz.1).2.1 hz
  rw [K₀,Euler.rawK,u] at hl
  rw [i₀] at h₁
  rw [j₀] at h₂
  by_contra ht
  linarith only [h₁,h₂,hl,hh.2 ht]

omit a b d in
lemma pay_congr {x y:I} {A B:Set I}
    (hi:inc h x y=ᵐ[volume] A) (ho:outSet h x y=ᵐ[volume] B) :
    K h x y=pay h x y A B := by
  rw [←pay_orig c.blocks.meas,pay,pay,measureReal_congr hi,measureReal_congr ho,
    setIntegral_congr_set hi,setIntegral_congr_set ho]

#print axioms corner_true


end Colouring.Continuum.Residual.Arms
