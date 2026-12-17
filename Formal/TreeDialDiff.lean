module

public import TreeWeightedPairTrial
public import TreeSplitInterp

@[expose] public section

open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Strip.Split
open ZPlateau Colouring.Tree
open Collapse (Bounded bbits)
variable {h k:Rule} {w:I→ℝ}

/-! W14. An exact tie between two parent rules forces their marked
score difference to vanish. The proof uses a signed density only
in the already verified quartic interpolation identity. -/

def priceDiff (h k:Rule) (w:I→ℝ) (v:T) :=
  (∫ z,w z)-inc h w (v.1,v.2.1)-out k w v.2

def balanceDiff (h k:Rule) (w:I→ℝ) (v:T) :=
  mass₃ w v*(bits k v-bits h v)*priceDiff h k w v

def chargeDiff (h k:Rule) (w:I→ℝ) (t:ℝ) (v:T) :=
  balanceDiff h k (weight w t) v

def contrast (h k:Rule) (w:I→ℝ) (v:T) :=
  (chargeDiff h k w 2 v-chargeDiff h k w (-2) v)-
    8*(chargeDiff h k w 1 v-chargeDiff h k w (-1) v)

lemma charge_bd (hh:Measurable h) (hk:Measurable k) (hw:Bounded w) (t:ℝ) :
    Bounded (chargeDiff h k w t) := by
  have he := bweight hw t
  exact ((b₃ he).mul ((bbits hk).sub (bbits hh))).mul
    (((Bounded.const _).sub ((binc hh he).comp (measurable_fst.prodMk measurable_snd.fst))).sub
      ((bout hk he).comp measurable_snd))

lemma contrast_zero (hh:Measurable h) (hk:Measurable k) (ho:Optimal 0 h) (ho':Optimal 0 k)
    (hw:Bounded w) :
    Bounded (contrast h k w) ∧ (∫ v,contrast h k w v)=0 := by
  have hv := le_antisymm (val_max hh ho hk) (val_max hk ho' hh)
  have he := interp hk (best hk ho') hw
  rw [hv] at he
  have h₁ := charge_bd hh hk hw
  have h₂ (t:ℝ) : (∫ v,chargeDiff h k w t v)=
      value k (weight w t)-value h (weight w t) := (int_val hh hk (bweight hw t)).symm
  refine ⟨((h₁ 2).sub (h₁ (-2))).sub ((Bounded.const 8).mul ((h₁ 1).sub (h₁ (-1)))),?_⟩
  unfold contrast;rw [integral_sub ((h₁ 2).sub (h₁ (-2))).int
    (((h₁ 1).sub (h₁ (-1))).int.const_mul _),integral_const_mul,
    integral_sub (h₁ 2).int (h₁ (-2)).int,integral_sub (h₁ 1).int (h₁ (-1)).int,
    h₂,h₂,h₂,h₂]
  linarith only [he,interp hh (best hh ho) hw]

lemma price_weight (hh:Measurable h) (hk:Measurable k) (hw:Bounded w) (hz:(∫ z,w z)=0)
    (v:T) (t:ℝ) : priceDiff h k (weight w t) v =
    priceDiff h k 1 v-t*(inc h w (v.1,v.2.1)+out k w v.2) := by
  have hi {F:I→ℝ} (hb:Bounded F) :
      (∫ z,weight w t z*F z)=(∫ z,F z)+t*(∫ z,w z*F z) := by
    simp only [weight,add_mul,mul_assoc,one_mul]
    rw [integral_add hb.int ((hw.mul hb).int.const_mul _),integral_const_mul]
  have hw' : (∫ z,weight w t z)=∫ z,(1:I→ℝ) z := by
    simpa [hz] using hi (F:=1) Bounded.one
  unfold priceDiff inc out
  rw [hw',hi (F:=fun z=>bits h (z,v.1,v.2.1)) ((bbits hh).comp (measurable_id.prodMk measurable_const)),
    hi (F:=fun z=>bits k (v.2.1,v.2.2,z)) ((bbits hk).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))]
  simp only [Pi.one_apply,one_mul]
  ring

#print axioms price_weight
#print axioms contrast_zero
end Colouring.Continuum.Strip.Split
