module

public import TreeHinge

@[expose] public section


/-!
Four-block transfer of reports/joint-ref-first.md §S7. Put H at the bottom
of the seed order, X immediately above it, L in the remaining region.
The parent rule need not be monotone. G is its complemented HHH block.
-/

open MeasureTheory Set
open scoped unitInterval

noncomputable section
namespace Colouring.Tree

def group₂ {α : Type} (x : I × I × α) : (I × I) × α := ((x.1,x.2.1),x.2.2)
private lemma group₂_pres {α : Type} [MeasureSpace α] [SFinite (volume : Measure α)] :
    MeasurePreserving (group₂ (α := α)) volume volume :=
  MeasurePreserving.symm MeasurableEquiv.prodAssoc volume_preserving_prodAssoc

def group₃ (x : Quad) : Triple × I := (left x,x.2.2.2)
private lemma group₃_pres : MeasurePreserving group₃ volume volume := by
  have a : MeasurePreserving (fun x : Quad => (x.2.2.2,left x)) volume volume := rot_pres
  have b : MeasurePreserving (Prod.swap : I × Triple → Triple × I) volume volume :=
    Measure.measurePreserving_swap
  exact b.comp a

def p₂ {α : Type} (A : Pairs) (S : Set α) := group₂ ⁻¹' (A ×ˢ S)
def p₃ (F : Event) (S : Set I) := group₃ ⁻¹' (F ×ˢ S)

private lemma p₂_meas {α : Type} [MeasureSpace α] [SFinite (volume : Measure α)]
    {A : Pairs} {S : Set α} (ha : MeasurableSet A) (hs : MeasurableSet S) :
    MeasurableSet (p₂ A S) := (ha.prod hs).preimage group₂_pres.measurable
private lemma p₃_meas {F : Event} {S : Set I} (hf : MeasurableSet F) (hs : MeasurableSet S) :
    MeasurableSet (p₃ F S) := (hf.prod hs).preimage group₃_pres.measurable

private lemma p₂_len {α : Type} [MeasureSpace α] [SFinite (volume : Measure α)]
    {A : Pairs} {S : Set α} (ha : MeasurableSet A) (hs : MeasurableSet S) :
    volume.real (p₂ A S) = volume.real A * volume.real S :=
  (group₂_pres.measureReal_preimage (ha.prod hs).nullMeasurableSet).trans (vprod _ _)
private lemma p₃_len {F : Event} {S : Set I} (hf : MeasurableSet F) (hs : MeasurableSet S) :
    volume.real (p₃ F S) = volume.real F * volume.real S :=
  (group₃_pres.measureReal_preimage (hf.prod hs).nullMeasurableSet).trans (vprod _ _)

structure Trial where
  s : I
  y : I
  h : s ≤ y
  G : Event
  A : Pairs
  mg : MeasurableSet G
  ma : MeasurableSet A
  hg : G ⊆ cube s
  ha : A ⊆ sq s

namespace Trial
variable (T : Trial)

def H := seg T.s
def Y := seg T.y
def Q := T.Hᶜ
def L := T.Yᶜ
def X := T.Y \ T.H
def C := flip T.s T.G
lemma hY : T.H ⊆ T.Y := fun _ h => ⟨h.1,h.2.trans T.h⟩
lemma hC : T.C ⊆ T.H ×ˢ T.H ×ˢ T.H := flip_sub _ _
lemma hA : T.A ⊆ T.H ×ˢ T.H := T.ha
lemma mH : MeasurableSet T.H := seg_meas _
lemma mY : MeasurableSet T.Y := seg_meas _
lemma mQ : MeasurableSet T.Q := T.mH.compl
lemma mL : MeasurableSet T.L := T.mY.compl
lemma mX : MeasurableSet T.X := T.mY.diff T.mH
lemma mC : MeasurableSet T.C := flip_meas _ T.mg

def rule : Event :=
  (univ ×ˢ T.Q ×ˢ T.H) ∪ (T.Y ×ˢ T.L ×ˢ T.Q) ∪ (T.H ×ˢ T.X ×ˢ T.X) ∪
    p₂ T.A T.X ∪ T.C

lemma measurable_rule : MeasurableSet T.rule :=
  ((((MeasurableSet.univ.prod (T.mQ.prod T.mH)).union (T.mY.prod (T.mL.prod T.mQ))).union
    (T.mH.prod (T.mX.prod T.mX))).union (p₂_meas T.ma T.mX)).union T.mC

lemma lenH : volume.real T.H = T.s := seg_len _
lemma lenY : volume.real T.Y = T.y := seg_len _
lemma lenQ : volume.real T.Q = 1 - (T.s:ℝ) := by
  rw [Q, measureReal_compl T.mH, probReal_univ, T.lenH]
lemma lenL : volume.real T.L = 1 - (T.y:ℝ) := by
  rw [L, measureReal_compl T.mY, probReal_univ, T.lenY]
lemma lenX : volume.real T.X = (T.y:ℝ) - T.s := by
  rw [X, measureReal_sdiff T.hY T.mH, T.lenY, T.lenH]

lemma count_M : M T.rule = (1-(T.s:ℝ))*T.s + T.y*(1-(T.y:ℝ))*(1-(T.s:ℝ)) +
    T.s*((T.y:ℝ)-T.s)^2 + volume.real T.A*((T.y:ℝ)-T.s) + M T.C := by
  have h₁ : ∀ x y, (x,y) ∈ T.A → x ∈ T.H ∧ y ∈ T.H := fun _ _ h => T.hA h
  have h₂ : ∀ x y z, (x,y,z) ∈ T.C → x ∈ T.H ∧ y ∈ T.H ∧ z ∈ T.H :=
    fun _ _ _ h => T.hC h
  have h₃ : ∀ x, x ∈ T.H → x ∈ T.Y := fun _ h => T.hY h
  rw [M, rule, measureReal_union _ T.mC, measureReal_union _ (p₂_meas T.ma T.mX),
    measureReal_union _ (T.mH.prod (T.mX.prod T.mX)),
    measureReal_union _ (T.mY.prod (T.mL.prod T.mQ)), p₂_len T.ma T.mX, M]
  · simp only [vprod, probReal_univ, lenH, lenY, lenQ, lenL, lenX]
    ring
  all_goals
    apply disjoint_left.2
    rintro ⟨x,y,z⟩ h k
    simp only [p₂, group₂, mem_prod, mem_preimage, mem_union, X, Q, L,
      mem_sdiff, mem_compl_iff] at h k
    grind

lemma both_eq : both T.rule =
    (T.Y ×ˢ T.L ×ˢ T.Q ×ˢ T.H) ∪ (T.H ×ˢ T.X ×ˢ T.X ×ˢ T.H) ∪
    p₂ T.A (T.X ×ˢ T.Y) ∪ p₃ (selected T.C T.A) T.X ∪ both T.C := by
  ext ⟨x,y,z,w⟩
  have h₁ : ∀ x y, (x,y) ∈ T.A → x ∈ T.H ∧ y ∈ T.H := fun _ _ h => T.hA h
  have h₂ : ∀ x y z, (x,y,z) ∈ T.C → x ∈ T.H ∧ y ∈ T.H ∧ z ∈ T.H :=
    fun _ _ _ h => T.hC h
  have h₃ : ∀ x, x ∈ T.H → x ∈ T.Y := fun _ h => T.hY h
  simp only [both, rule, p₂, p₃, group₂, group₃, selected, left, mem_prod, mem_inter_iff,
    mem_preimage, mem_union, X, Q, L, mem_sdiff, mem_compl_iff, mem_univ]
  by_cases hz : z ∈ T.H <;> grind

lemma count_J : J T.rule =
    T.y*(1-(T.y:ℝ))*(1-(T.s:ℝ))*T.s + (T.s:ℝ)^2*((T.y:ℝ)-T.s)^2 +
    volume.real T.A*((T.y:ℝ)-T.s)*T.y + M (selected T.C T.A)*((T.y:ℝ)-T.s) + J T.C := by
  have h₁ : ∀ x y, (x,y) ∈ T.A → x ∈ T.H ∧ y ∈ T.H := fun _ _ h => T.hA h
  have h₂ : ∀ x y z, (x,y,z) ∈ T.C → x ∈ T.H ∧ y ∈ T.H ∧ z ∈ T.H :=
    fun _ _ _ h => T.hC h
  have h₃ : ∀ x, x ∈ T.H → x ∈ T.Y := fun _ h => T.hY h
  have m := selected_meas T.mC T.ma
  rw [J, T.both_eq, measureReal_union _ (both_meas T.mC), measureReal_union _ (p₃_meas m T.mX),
    measureReal_union _ (p₂_meas T.ma (T.mX.prod T.mY)),
    measureReal_union _ (T.mH.prod (T.mX.prod (T.mX.prod T.mH))),
    p₂_len T.ma (T.mX.prod T.mY), p₃_len m T.mX, M, J]
  · simp only [vprod, lenH, lenY, lenQ, lenL, lenX]
    ring
  all_goals
    apply disjoint_left.2
    rintro ⟨x,y,z,w⟩ h k
    simp only [both, p₂, p₃, group₂, group₃, selected, left, mem_prod, mem_inter_iff,
      mem_preimage, mem_union, X, Q, L, mem_sdiff, mem_compl_iff] at h k
    grind

lemma selected_C :
    M (selected T.C T.A) = T.s*volume.real T.A - M (selected T.G T.A) := by
  have hs : selected T.G T.A ⊆ T.H ×ˢ T.A := fun _ h => ⟨(T.hg h.1).1,h.2⟩
  have he : selected T.C T.A = T.H ×ˢ T.A \ selected T.G T.A := by
    ext x
    exact ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,fun k => h.1.2 k.1⟩,fun h =>
      ⟨⟨⟨h.1.1,T.ha h.1.2⟩,fun k => h.2 ⟨k,h.1.2⟩⟩,h.1.2⟩⟩
  rw [M, he, measureReal_sdiff hs (selected_meas T.mg T.ma), vprod, T.lenH, M]

theorem count :
    M T.rule - J T.rule =
      let q := 1-(T.s:ℝ)
      let t := 1-(T.y:ℝ)
      let D := (T.y:ℝ)-T.s
      let u := 1-q-t
      t*(1-t)*q^2+q*T.s+q*(T.s:ℝ)^3+(u-D)*M T.G-J T.G+q*D^2*T.s+D*excess u T.G T.A := by
  rw [count_M, count_J, T.selected_C, C, flip_M T.mg T.hg, flip_J T.mg T.hg]
  unfold excess
  dsimp only
  ring

end Trial
end Colouring.Tree
#print axioms Colouring.Tree.Trial.count
