module

public import StrictMatchFresh
public import StrictMatchReach
public import TreeLargeComparison
public import SharpMatchSlab

@[expose] public section


/-! K07. Outside the trial interval all participating sections have fixed values. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y z ξ : I} {p : Blocks}

variable {k:Rule}
def Before (g h:Rule) (w:I) : Prop :=
  ∀ᵐ v : T, v.2.1 ∈ Ioo (lowerCut g) w → v.2.2 ∈ Large.region g w →
    (v.1 < lowerCut (flipOuter g) → h v ≠ true) ∧ (w < v.1 → h v = true)
def After (g h:Rule) (w:I) : Prop :=
  ∀ᵐ v : T, v.1 ∈ Large.region g w → v.2.1 ∈ Large.region g w →
    (v.1 < lowerCut g → v.2.1 < lowerCut g) →
    (v.2.2 < lowerCut (flipOuter g) → h v ≠ true) ∧ (w < v.2.2 → h v = true)

lemma After.same (d:After g h w) (hc:changesWithin g h k w) : After g k w := by
  filter_upwards [d,hc] with v hv hh hy hz hq
  constructor
  · intro hu
    have he : k v=h v:=by
      by_contra ht
      exact hu.not_gt (hh ht).2.2.1.1
    rw [he];exact (hv hy hz hq).1 hu
  intro hu
  have he : k v=h v:=by
    by_contra ht
    exact hu.not_gt (hh ht).2.2.1.2
  rw [he];exact (hv hy hz hq).2 hu

variable (a:Source g r)
include a
lemma before_full : Before g g 1 := by
  filter_upwards [a.pins.first] with v hv h _
  exact ⟨fun h' h''=>h.1.not_gt ((hv h').mp h'').1,fun h'=>(h'.not_ge v.1.2.2).elim⟩
lemma after_full : After g g 1 := by
  filter_upwards [a.pins.last] with v hv _ h _
  exact ⟨fun h' h''=>h.1.not_gt ((hv h').mp h'').1,fun h'=>(h'.not_ge v.2.2.2.2).elim⟩

variable (c:Fresh g h r l p)
include c
lemma Fresh.span : cEdge g r≤σ l := by
  change (cEdge g r:ℝ)≤1-(l:ℝ)
  rw [a.edge]
  have hm:=c.size
  unfold coreF at hm
  linarith only [hm]

variable (hw:σ l < w) (hw':∀ᵐ i,σ l < i → i < w → p.lo i=σ l ∧ p.hi i=w)
include hw hw'

lemma before_cut : Before g h w := by
  have hq := a.qedge.trans_le (Fresh.span a c)
  have ht := a.pins.order
  filter_upwards [c.idle,c.cube,c.wing,a.pins.first,
    measurePreserving_fst.quasiMeasurePreserving.ae (c.blocks.above_edge hw hw'),
    measurePreserving_snd.quasiMeasurePreserving.ae (measurePreserving_fst.quasiMeasurePreserving.ae hw'),
    measurePreserving_snd.quasiMeasurePreserving.ae
      (measurePreserving_snd.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g)))]
    with v hi hc hwg hp ha h' hn hx hy
  constructor
  · intro hu
    rw [hi (.inl (fun h => (hu.trans ht).not_gt h.1))]
    exact fun h => hx.1.not_gt ((hp hu).mp h).1
  · intro hu
    have hh := hw.trans hu
    rcases lt_or_gt_of_ne hn with h₀|h₀
    · exact (hwg (hq.trans hh) hx.1 hy.1 h₀ (.inl hh)).mpr
        ⟨hh,hx.2.trans_le (ha hu).1⟩
    by_contra he
    obtain ⟨hs',hh',_⟩ := (hc (hq.trans hh) hx.1 h₀ (.inl hh)).mp he
    exact hu.not_ge (hh'.le.trans_eq (h' hs' hx.2).2)

lemma after_cut : After g h w := by
  have he := Fresh.span a c
  filter_upwards [c.idle,c.cube,a.pins.last,
    measurePreserving_snd.quasiMeasurePreserving.ae (measurePreserving_snd.quasiMeasurePreserving.ae
      a.upper),
    measurePreserving_snd.quasiMeasurePreserving.ae (measurePreserving_fst.quasiMeasurePreserving.ae hw'),
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g)),
    measurePreserving_snd.quasiMeasurePreserving.ae
      (measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g)))]
    with v hi hc' hv hf h' hn hn' hy hz hq
  constructor
  · intro hu
    rw [hi (.inr hu)]
    exact fun h => hz.1.not_gt ((hv hu).mp h).1
  · intro hu
    rcases lt_or_gt_of_ne hn' with h₀|h₀
    · rw [hi (.inl (fun h => h₀.not_gt h.2.1))]
      exact hf ((he.trans_lt hw).trans hu) _ h₀ _ (lt_of_le_of_lt (lowerCut _).2.1 hy.1)
    have h₁ := lt_of_le_of_ne (le_of_not_gt (fun h => h₀.not_gt (hq h))) hn.symm
    by_contra hd'
    obtain ⟨hs',_,hh'⟩ := (hc' h₁ h₀ (h₀.trans (hz.2.trans hu)) (.inr (.inr (hw.trans hu)))).mp hd'
    exact (hw.trans hu).not_ge (hh'.le.trans_eq (h' hs' hz.2).1)

#print axioms before_cut
#print axioms after_cut

end Colouring.Continuum.Residual.Arms.Step

