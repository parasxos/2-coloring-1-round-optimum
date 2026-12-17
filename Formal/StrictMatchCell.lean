module

public import StrictMatchBound
public import StrictMatchCost

@[expose] public section


/-! K07. Ordered prices force a uniform restriction on each column with a free hit. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y z ξ : I} {p : Blocks}

open ResetData
variable (a:Source g r) (c:Fresh g h r l p) (o:WeightedLayer.Stable g r)


structure Cell (g h : Rule) (r l i j : I) : Prop where
  same : ∀ᵐ x:I, x<σ l → h (x,i,j) = g (x,i,j)
  free : ∀ᵐ x:I, σ l<x → h (x,i,j)=true
  rows : ∀ᵐ x:I, x<σ l → h (i,j,x) = g (i,j,x)
  high : N h i j ≤ 1 - q g
  force : D h i j<coreF g r → ∀ᵐ x:I, lowerCut g<x → h (x,i,j)=true
  fill : ∀ w:I, w≤σ l → ∀ ε:ℝ, 0≤ε →
    (∀ᵐ x:I, lowerCut g<x → x<w → 1-q g-ε ≤ N h x i) →
    (coreK g r-ε)*(N h i j-l) ≤ max (N h i j-coreF g r) 0*(1-t g-D h i j) + ((σ l:ℝ)-w)

include a c o
theorem cells : ∀ᵐ v:Pair, cEdge g r < v.1 → v.1<σ l → lowerCut g<v.2 →
    v.2<σ l → Cell g h r l v.1 v.2 := by
  have h₁ : MeasurePreserving (Prod.fst:Pair → I) volume volume := measurePreserving_fst
  have h₂ : MeasurePreserving (Prod.snd:Pair → I) volume volume := measurePreserving_snd
  have ha:=offers a c o (fun _ => Ioi (σ l)) (fun v => filled h (endT g) v.1 v.2)
    (measurableSet_Ioi.preimage measurable_snd)
    (((event_meas c.meas).preimage (measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk measurable_snd))).union
        ((measurableSet_Ioi (a:=endT g)).preimage measurable_snd))
  filter_upwards [ae_before (Layer.idle_low c),ae_after (Layer.idle_low c),ae_before (upper_pin a c),
    ae_before (bounds a c),ae_after (bounds a c),ae_before (force a c o),
    h₁.quasiMeasurePreserving.ae (ae_rev (in_charge a c)),
    h₂.quasiMeasurePreserving.ae (ae_fwd (out_charge a c)),ha]
    with v hr hr' hu hp ho hf hi hd ha hv hv' hw hw'
  have hu' : ∀ᵐ x:I, (σ l<x → h (x,v.1,v.2)=true) ∧ (h (x,v.1,v.2)=true → lowerCut g<x) := by
    filter_upwards [hu,hp,volume.ae_ne (lowerCut g)] with x hx hx' he
    exact ⟨fun h => hx h (a.qedge.trans hv) hv' hw,fun hb =>
      lt_of_le_of_ne (le_of_not_gt fun h => hx'.1 h hv hb) he.symm⟩
  have ho' : ∀ᵐ y:I, h (v.1,v.2,y) = true → lowerCut (flipOuter g)<y := by
    filter_upwards [ho,volume.ae_ne (lowerCut (flipOuter g))] with y hy hn ht
    exact lt_of_le_of_ne (le_of_not_gt fun he => hy.2 (a.pins.order.trans hw) he ht) hn.symm
  refine ⟨hr.mono fun _ hx hx' => hx hx' hv' hw',hu'.mono fun _ hx => hx.1,
    hr'.mono fun _ hz => hz hv' hw',?_,?_,?_⟩
  · rw [q,← length]
    exact len_ae (show inc h v.1 v.2 ≤ᵐ[volume] Ioi (lowerCut g) from hu'.mono fun _ hx => hx.2)
  · intro h'
    filter_upwards [hi,hf] with x hx hx' ht
    unfold coreF at h'
    exact hx' (a.qedge.trans hv) (by linarith only [show N h x v.1 ≤ 1 - t g from hx ht,h'])
  · intro w hw₀ ε he hn
    have hu := cost_of he c.meas hw₀ hu' hn ho' hd rfl (ha (a.qedge.trans hv) hw)
    rw [unitInterval.coe_symm_eq,sub_sub_cancel] at hu
    exact hu

omit o in
lemma cover : ∀ᵐ v:Pair, lowerCut g<v.1 → v.1<σ l → lowerCut g<v.2 → v.2<σ l →
    ∀ x:I, g (x,v.1,v.2)=true → 1-(x:ℝ) ≤ N h v.1 v.2 := by
  filter_upwards [ae_before (Layer.idle_low c),ae_before (upper_pin a c)] with v hr hu hi hi' hj hj' y hy
  rw [← length]
  refine len_ae (show Ioi y ≤ᵐ[volume] inc h v.1 v.2 from ?_)
  filter_upwards [hr,hu,volume.ae_ne (σ l)] with x hx hx' hn hc
  rcases lt_or_gt_of_ne hn with h|h
  · exact (hx h hi' hj').trans
      (Bool.le_iff_imp.mp (a.pins.state.alt (le_of_lt (show y<x from hc)) le_rfl le_rfl) hy)
  exact hx' h hi hi' hj

#print axioms cells



end Colouring.Continuum.Residual.Arms.Step
