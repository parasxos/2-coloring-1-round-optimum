module

public import StrictOneFlatInitial
public import StrictResetFinal

@[expose] public section


/-! A14. An exact outgoing trial on a one-flat prefix with arbitrary tolerance on the income estimate. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.OneFlat
open ZPlateau Hessian Strip ResetData
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (c : Prefix f g h l p)


structure Cell (g h : Rule) (l i j : I) : Prop where
  same : ∀ᵐ x:I, x<σ l → h (x,i,j) = g (x,i,j)
  free : ∀ᵐ x:I, σ l<x → h (x,i,j)=true
  rows : ∀ᵐ x:I, x<σ l → h (i,j,x) = g (i,j,x)
  high : N h i j ≤ 1 - q g
  force : D h i j<t g → ∀ᵐ x:I, lowerCut g<x → h (x,i,j)=true
  fill : ∀ w:I, w≤σ l → ∀ ε:ℝ, 0≤ε →
    (∀ᵐ x:I, lowerCut g<x → x<w → 1-q g-ε ≤ N h x i) →
    (u g-ε)*(N h i j-l) ≤ max (N h i j-t g) 0*(1-t g-D h i j) + ((σ l:ℝ)-w)

include a b c
theorem cells : ∀ᵐ v:Pair, edge g < v.1 → v.1<σ l → lowerCut g<v.2 →
    v.2<σ l → Cell g h l v.1 v.2 := by
  have h₁ : MeasurePreserving (Prod.fst:Pair → I) volume volume := measurePreserving_fst
  have h₂ : MeasurePreserving (Prod.snd:Pair → I) volume volume := measurePreserving_snd
  have hl := c.low_first a
  have hp := c.lower_pin a
  have ho := c.out_flat a
  have hi := c.in_first a
  rw [end_cut a b] at hl hp ho hi
  filter_upwards [ae_before c.residual,ae_after c.residual,ae_before (c.upper_pin a),
    ae_before hp,ae_after hl,c.force,
    h₁.quasiMeasurePreserving.ae (ae_rev hi),h₂.quasiMeasurePreserving.ae (ae_fwd ho),
    ordered_fill c.meas c.opt (σ l) (lowerCut (flipOuter g))]
    with v hr hr' hu hp ho hf hi hd ha hv hv' hw hw'
  have hu' : ∀ᵐ x:I, (σ l<x → h (x,v.1,v.2)=true) ∧ (h (x,v.1,v.2)=true → lowerCut g<x) := by
    filter_upwards [hu,hp,volume.ae_ne (lowerCut g)] with x hx hx' he
    exact ⟨fun h => hx h ((left_core a.term.sel).trans hv) hv' hw,fun hb =>
      lt_of_le_of_ne (le_of_not_gt fun h => hx' h hv hb) he.symm⟩
  have ho' : ∀ᵐ y:I, h (v.1,v.2,y) = true → lowerCut (flipOuter g)<y := by
    filter_upwards [ho,volume.ae_ne (lowerCut (flipOuter g))] with y hy hn ht
    exact lt_of_le_of_ne (le_of_not_gt fun he => hy (a.term.sel.orient.trans_lt hw) he ht) hn.symm
  refine ⟨hr.mono fun _ hx hx' => hx hx' hv' hw',hu'.mono fun _ hx => hx.1,
    hr'.mono fun _ hz => hz hv' hw',?_,?_,?_⟩
  · rw [q,← length]
    exact len_ae (show inc h v.1 v.2 ≤ᵐ[volume] Ioi (lowerCut g) from hu'.mono fun _ hx => hx.2)
  · intro h'
    filter_upwards [hi,hf] with x hx hx' ht
    exact hx'.1 (by linarith only [show N h x v.1 ≤ 1 - t g from hx ht,h'])
  · intro w hw ε he hn
    have hu := fill_cost_of he (le_refl 0) c.meas hw hu' hn ho' hd (add_zero _).symm ha
    rw [sub_zero,unitInterval.coe_symm_eq,sub_sub_cancel] at hu
    exact hu

omit b in
lemma cover : ∀ᵐ v:Pair, lowerCut g<v.1 → v.1<σ l → lowerCut g<v.2 → v.2<σ l →
    ∀ x:I, g (x,v.1,v.2)=true → 1-(x:ℝ) ≤ N h v.1 v.2 := by
  filter_upwards [ae_before c.residual,ae_before (c.upper_pin a)] with v hr hu hi hi' hj hj' y hy
  rw [← length]
  refine len_ae (show Ioi y ≤ᵐ[volume] inc h v.1 v.2 from ?_)
  filter_upwards [hr,hu,volume.ae_ne (σ l)] with x hx hx' hn hc
  rcases lt_or_gt_of_ne hn with h|h
  · exact (hx h hi' hj').trans
      (Bool.le_iff_imp.mp (a.flat.alt (le_of_lt (show y<x from hc)) le_rfl le_rfl) hy)
  exact hx' h hi hi' hj

#print axioms cells

end Colouring.Continuum.OneFlat
