module

public import StrictMatchLayer
public import SharpMatchBlocks

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large Colouring.Tree
open WeightedLayer (Guard Stable plateauLength)
variable {g h k:Rule} {r x y l β d w i j : I} {p:Blocks}

/-! K07. Variable widths on the optimizing prefix. Only the previously
established strips are known to have equal width. -/

def Interior (p:Blocks) (l:I) :=
  ∀ᵐ i,σ l< i → σ l≤p.lo i ∧ p.lo i < i ∧ i <p.hi i
structure Cut (p:Blocks) (l w:I) : Prop where
  low : σ l<w
  inner : Interior p l
  below : Boundary p l w
  above : ∀ᵐ i,w< i → w≤p.lo i

lemma fresh_bare (c:Fresh g h r l p) : Bare g h r l p :=
  ⟨c.size,c.meas,c.guard,c.value,c.cube,c.wing,c.cross,c.idle⟩

lemma fresh_cut (c:Fresh g h r l p) (hw:σ l < w)
    (hu:∀ᵐ i,σ l < i → i < w → p.lo i=σ l ∧ p.hi i=w) : Cut p l w := by
  refine ⟨hw,?_,?_,?_⟩
  · filter_upwards [c.blocks.interior] with i hi hx
    exact ⟨(hi hx).1,(hi hx).2.1,(hi hx).2.2.1⟩
  · exact hu.mono fun _ h h₁ h₂=>(h h₁ h₂).2.le
  exact (c.blocks.above_edge hw hu).mono fun _ h h₁=>(h h₁).1

lemma Cut.push (c:Cut p l w) (hb:l<β) : Cut (p.push l β) β w := by
  have he:=unitInterval.symm_lt_symm.mpr hb
  refine ⟨he.trans c.low,?_,?_,?_⟩
  · filter_upwards [c.inner,volume.ae_ne (σ l)] with i hi hn hx
    rcases lt_or_gt_of_ne hn with h|h
    · simp only [Blocks.push,ite_eq_right h.not_gt]
      exact ⟨le_rfl,hx,h⟩
    simp only [Blocks.push,ite_eq_left h]
    exact ⟨he.le.trans (hi h).1,(hi h).2⟩
  · filter_upwards [c.below] with i hi _ hy
    by_cases h:σ l< i
    · simp only [Blocks.push,ite_eq_left h]
      exact hi h hy
    simp only [Blocks.push,ite_eq_right h]
    exact c.low.le
  filter_upwards [c.above] with i hi hx
  simp only [Blocks.push,ite_eq_left (c.low.trans hx)]
  exact hi hx

namespace Bare
variable (a:Source g r) (c:Bare g h r l p) (u:Cut p l w)
include a c u


lemma before : Before g h w := by
  have hq := a.qedge.trans_le (Bare.span a c)
  have ht := a.pins.order
  filter_upwards [c.idle,c.cube,c.wing,a.pins.first,
    measurePreserving_fst.quasiMeasurePreserving.ae u.above,
    measurePreserving_snd.quasiMeasurePreserving.ae (measurePreserving_fst.quasiMeasurePreserving.ae u.below),
    measurePreserving_snd.quasiMeasurePreserving.ae
      (measurePreserving_snd.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g)))]
    with v hi hc hwg hp ha h' hn hx hy
  constructor
  · intro hu
    rw [hi (.inl (fun h => (hu.trans ht).not_gt h.1))]
    exact fun h => hx.1.not_gt ((hp hu).mp h).1
  · intro hu
    have hh := u.low.trans hu
    rcases lt_or_gt_of_ne hn with h₀|h₀
    · exact (hwg (hq.trans hh) hx.1 hy.1 h₀ (.inl hh)).mpr
        ⟨hh,hx.2.trans_le (ha hu)⟩
    by_contra he
    obtain ⟨hs',hh',_⟩ := (hc (hq.trans hh) hx.1 h₀ (.inl hh)).mp he
    exact hu.not_ge (hh'.le.trans (h' hs' hx.2))

lemma after : After g h w := by
  have he := Bare.span a c
  filter_upwards [c.idle,c.cube,a.pins.last,
    measurePreserving_snd.quasiMeasurePreserving.ae (measurePreserving_snd.quasiMeasurePreserving.ae
      a.upper),
    measurePreserving_snd.quasiMeasurePreserving.ae (measurePreserving_fst.quasiMeasurePreserving.ae u.inner),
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
      exact hf ((he.trans_lt u.low).trans hu) _ h₀ _ (lt_of_le_of_lt (lowerCut _).2.1 hy.1)
    have h₁ := lt_of_le_of_ne (le_of_not_gt (fun h => h₀.not_gt (hq h))) hn.symm
    by_contra hd'
    obtain ⟨hs',_,hh'⟩ := (hc' h₁ h₀ (h₀.trans (hz.2.trans hu)) (.inr (.inr (u.low.trans hu)))).mp hd'
    exact hu.not_gt ((hh'.trans (h' hs').2.1).trans hz.2)


lemma compare (o:Stable g r)
    (hk:Measurable k) (hc:changesWithin g h k w) :
    accrued g k r w ≤ accrued g h r w ∧
    (accrued g k r w = accrued g h r w → Tree.M (piece g k w)=Tree.M (piece g h w)) := by
  have hb:=before a c u
  have ha:=after a c u
  have he:=top_shift a c.meas hk hb ha hc
  have hg:=guarded a c.guard hc
  rw [c.value] at he
  refine ⟨sub_nonpos.mp (he.trans_le (sub_nonpos.mpr (o.best k hk hg))),fun h₀ => ?_⟩
  have hm:=o.tie k hk hg (sub_eq_zero.mp (he.symm.trans (sub_eq_zero.mpr h₀)))
  have ht:=o.tie h c.meas c.guard c.value
  linarith only [hm,ht,shift a c.meas hk hb ha hc 0,shift a c.meas hk hb ha hc 1]


end Bare
#print axioms Bare.compare
end Colouring.Continuum.Residual.Arms.Step
