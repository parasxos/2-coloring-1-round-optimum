module

public import TreeSplitEqual

@[expose] public section


/-! A09. Local interface for two consecutive strips. Their exterior
limits and the decisions on the adjacent wing are unchanged by resets
below them. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip.Split
open ZPlateau Colouring.Tree
open Collapse (Bounded bbits)

variable {f g h k : Rule} {e X s m l β r d : I} {w : I → ℝ} {Y Z : Set I}

structure Joint (g k : Rule) (r m d : I) : Prop where
  meas : Measurable k
  opt : Optimal 0 k
  upper : m < r
  lower : d < m
  gap : lowerCut g < d
  less : lowerCut (flipOuter g) < lowerCut g
  idle : ∀ᵐ v : T, v.1 < lowerCut g ∨ v.2.2 < lowerCut (flipOuter g) → k v = g v
  first : ∀ᵐ v : T, v.1 < lowerCut g → d < v.2.1 → k v ≠ true
  last : ∀ᵐ v : T, lowerCut g < v.2.1 → v.2.2 < lowerCut (flipOuter g) → k v ≠ true
  center : ∀ᵐ v : T, lowerCut g < v.1 → v.2.1 ∈ Ioo (lowerCut g) r → lowerCut g < v.2.2 →
    (d < v.1 ∨ d < v.2.1 ∨ d < v.2.2) →
    (k v ≠ true ↔ (m < v.2.1 ∧ v.1 < r ∧ v.2.2 < m) ∨
      (d < v.2.1 ∧ v.2.1 < m ∧ v.1 < m ∧ v.2.2 < d))
  wing : ∀ᵐ v : T, v.1 ∈ Ioo d r → v.2.1 ∈ Ioo (lowerCut g) r →
    lowerCut (flipOuter g) < v.2.2 → v.2.2 < lowerCut g →
    (k v = true ↔ (m < v.1 ∧ v.2.1 < m) ∨ v.2.1 < d)
  cross : ∀ᵐ v : T, d < v.1 → v.2.1 ∈ Ioo (lowerCut (flipOuter g)) (lowerCut g) →
    lowerCut (flipOuter g) < v.2.2 → k v = true

private lemma exterior_idle {p : Blocks} (b : Prefix f g h l p)
    (a : Endpoint f g e X s m) (c : Layer f g h l β) :
    ∀ᵐ v : T, v.1 < lowerCut g ∨ v.2.2 < lowerCut (flipOuter g) →
      Layer.extendRule g h l β v = g v ∧ h v = g v := by
  filter_upwards [c.idle_ext b a,b.idle] with v he hh hm
  exact ⟨he (hm.imp_left fun h' hi => h'.not_gt hi.1),hh (hm.imp_left fun h' hi => h'.not_gt hi.1)⟩

theorem joint {p : Blocks} (b : Prefix f g h l p) (a : Endpoint f g e X s m)
    (c : Layer f g h l β) (hr : σ l < r)
    (hv : ∀ᵐ i, σ l < i → i < r → p.lo i = σ l ∧ p.hi i = r) :
    Joint g (Layer.extendRule g h l β) r (σ l) (σ β) := by
  have hw := unitInterval.symm_lt_symm.mpr c.wider
  have mp : MeasurePreserving (fun v:T => v.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  obtain ⟨hm,ho⟩ := c.optimal b a
  refine ⟨hm,ho,hr,hw,c.gap a,Layer.order a,?_,?_,?_,?_,?_,?_⟩
  · exact (exterior_idle b a c).mono fun _ he h' => (he h').1
  · filter_upwards [exterior_idle b a c,b.lower_pin a] with v he hp hx hi
    rw [(he (.inl hx)).1,← (he (.inl hx)).2]
    exact hp hx ((unitInterval.symm_lt_symm.mpr c.low).trans hi)
  · filter_upwards [exterior_idle b a c,b.low_out a] with v he hp hi hz
    rw [(he (.inr hz)).1,← (he (.inr hz)).2]
    exact hp ((Layer.less_cut a).trans hi) hz
  · filter_upwards [c.cube_ext b a,mp.quasiMeasurePreserving.ae hv,
      mp.quasiMeasurePreserving.ae (volume.ae_ne (σ l))] with v he hp hn hx hi hz ht
    rw [he hx hi.1 hz ht]
    rcases lt_or_gt_of_ne hn with hl|hl
    · simp only [Blocks.push,hl.not_gt,hl,ite_false,false_and,false_or,true_and]
    obtain ⟨h₁,h₂⟩ := hp hl hi.2
    simp only [Blocks.push,hl,hl.not_gt,hw.trans hl,ite_true,h₁,h₂,false_and,or_false,true_and]
  · filter_upwards [c.wing_ext b a,measurePreserving_fst.quasiMeasurePreserving.ae hv]
      with v he hp hx hi hz hz'
    rw [he ((c.gap a).trans hx.1) hi.1 hz hz' (.inl hx.1)]
    by_cases h' : σ l < v.1
    · simp only [Blocks.push,h',ite_true,(hp h' hx.2).1,hx.1,true_and]
      exact ⟨Or.inl,fun h => h.elim id fun hl => hl.trans hw⟩
    simp only [Blocks.push,h',ite_false,hx.1,true_and,false_and,false_or]
  filter_upwards [c.cross_ext b a] with v he hx hi hz
  exact he hx hi.1 hi.2 hz

#print axioms joint
end Colouring.Continuum.Strip.Split
