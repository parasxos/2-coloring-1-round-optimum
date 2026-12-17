module

public import StrictCornerOffer

@[expose] public section


/-! W09. Vanishing exterior product after subtracting the last pure strip. -/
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

abbrev cradle (g:Rule) (l:I) := rightSet g l ∩ leftSet g l
lemma initial_cradle (d:Regime g h l) : initial g l⊆cradle g l :=
  fun _ h => ⟨H_sub d.phase.alpha.le h,d.phase.sb h⟩

include a b c d
theorem no_chain :
    ∀ᵐ x:I,x∈rightSet g l → ∀ᵐ y:I,y∈leftSet g l →
      ∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l → h (x,v)=true ∨ h (v.1,v.2,y)=true := by
  filter_upwards [Swap.before (weak_bit c.blocks.meas c.blocks.opt),
    ae_fwd (edges_cash a b c d.phase.toBorder),right_range a b c] with x hw he hx hx'
  filter_upwards [Swap.after (residual_out a c)] with y hy hy'
  filter_upwards [hw,measurePreserving_fst.quasiMeasurePreserving.ae he,hy] with v hv he hh hi hj
  by_contra! h
  have hu := hy'.2
  rw [unitInterval.coe_symm_eq] at hu
  have hl := (hx hx').2
  unfold K₀ Euler.rawK at hl
  have hb := (he hx'.1 hi).1 hx'
  unfold i₀ at hb
  have ht := Mark.height_gap g l
  unfold u at hl
  unfold Large.gap at hl ht
  linarith only [hv.2 h.1,hh hi hj hy'.1 h.2,hl,hb,hu,ht]

open Swap (Change orig citizen)
variable (hw:σ l<w) (hu:∀ᵐ i,σ l < i → i<w → p.lo i=σ l ∧ p.hi i=w)
include hw hu
lemma anchored_change :
    ∀ᵐ i:I,i∈E₁ l w → ∀ᵐ x:I,x∈J g l →
      ∀ᵐ v:Pair,Change g l w (citizen g h l x) (orig h c.blocks.meas i) (orig h c.blocks.meas x) v := by
  have ht := Swap.typical a b c d hw hu
  have hq := (child_gap a c.blocks).1
  have hlast := Swap.geometry a c hw hu
  filter_upwards [Swap.basis a b c hw hu,ht,hu] with i hi h₁ h₃ h'
  filter_upwards [ht] with x hxt hm
  filter_upwards [hi h',hxt,h₁,measurePreserving_fst.quasiMeasurePreserving.ae (zone g l),
      measurePreserving_snd.quasiMeasurePreserving.ae (zone g l),
      measurePreserving_fst.quasiMeasurePreserving.ae hlast,
      measurePreserving_snd.quasiMeasurePreserving.ae hlast] with v hv i j hi hj gi gj
  exact Swap.changes a.term.sel hq hv
    (Swap.typical_left a.term.sel hq hw hm h' i j hi hj gi c.blocks.meas)
    (Swap.typical_center a.term.sel hq hm h' i j hi hj gi c.blocks.meas (h₃ h'.1 h'.2).1 hv)
    (Swap.typical_right a.term.sel hq hw hm h' i j hi hj gi gj c.blocks.meas)

omit a b c d hw hu in
lemma vanish_cross (hh:Measurable h) (hq:lowerCut g<σ l) (w:I)
    (hx:∀ᵐ v:Pair,Change g l w (citizen g h l x) (orig h hh i) (orig h hh x) v)
    (hy:∀ᵐ v:Pair,Change g l w (citizen g h l y) (orig h hh i) (orig h hh y) v)
    (he:∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l → h (x,v)=true ∨ h (v.1,v.2,y)=true) :
    Hessian.outer h x y=Hessian.outer h x i+Hessian.outer h i y-Hessian.outer h i i := by
  have hb (x y:I) : Integrable (fun v:Pair => W h x v.1 v.2 * W h v.1 v.2 y) volume :=
    ((Stripe.left_bit hh x).bd.mul (Stripe.right_bit hh y).bd).int
  erw [Hessian.outer,Hessian.outer,Hessian.outer,Hessian.outer,
    ←integral_add (hb x i) (hb i y),←integral_sub ((hb x i).add (hb i y)) (hb i i)]
  apply integral_congr_ae
  filter_upwards [hx,hy,he] with v h₁ h₂ hvv
  have eq : (W h x v.1 v.2-W h i v.1 v.2)*(W h v.1 v.2 y-W h v.1 v.2 i)=0 := by
    change ((orig h hh x).L v-(orig h hh i).L v)*((orig h hh y).R v-(orig h hh i).R v)=_
    rw [h₁.L,h₂.R]
    by_cases h:v∈J g l ×ˢ J g l
    · have h₃ : v∉J g l ×ˢ Strip.band g := fun hv => h.2.1.not_gt hv.2.2
      have h₄ : v∉Strip.band g ×ˢ Strip.band g := fun hv => h.2.1.not_gt hv.2.2
      have h₅ : v∉ (J g l ∪ E₁ l w) ×ˢ E₁ l w := fun hv => h.2.2.not_gt hv.2.1
      rw [indicator_of_mem h,indicator_of_mem h,indicator_of_notMem h₃,
        indicator_of_notMem h₄,indicator_of_notMem h₅]
      rcases hvv h.1 h.2 with hm|hm
      · simp [citizen,W_true hm]
      simp [citizen,W_true hm]
    rw [indicator_of_notMem h,indicator_of_notMem h]
    by_cases hw:v∈(J g l ∪ E₁ l w) ×ˢ E₁ l w
    · have hn : v.2∉Strip.band g := fun h => (h.2.trans hq).not_gt hw.2.1
      simp [indicator,hn]
    rw [indicator_of_notMem hw,add_zero,mul_zero]
  simp only [Pi.add_apply,Pi.sub_apply]
  linarith only [eq]

#print axioms no_chain
#print axioms anchored_change
#print axioms vanish_cross


end Colouring.Continuum.Residual.Arms
