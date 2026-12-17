module

public import TreeChildSwap

@[expose] public section


/-! W03. The reflected optimizer remains an optimizer of the entire parent.
No independent support theorem for the child is needed. -/
open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Residual.Arms

structure Free (A B : Set I) (ρ : I → I) (h : Rule) (v : T) : Prop where
  left : v.2.1∈B → h (ρ v.1,v.2.1,v.2.2)=h v
  middle : v.1∉A → v.2.2∉B → h (v.1,ρ v.2.1,v.2.2)=h v
  right : v.2.1∈A → h (v.1,v.2.1,ρ v.2.2)=h v

variable {S A B : Set I} {ρ : I → I} {h : Rule} (d : Gates S A B ρ)

include d
theorem Gates.pair_law (hf : ∀ᵐ v:T, Free A B ρ h v) :
    ∀ᵐ v:Tree.Quad, h (switch A ρ (Tree.left v)) = h (Tree.left (coupling A B ρ v)) ∧
      h (switch A ρ v.2) = h (coupling A B ρ v).2 := by
  have lp : MeasurePreserving Tree.left volume volume :=
    (MeasurePreserving.id volume).prod ((MeasurePreserving.id volume).prod measurePreserving_fst)
  have rp : MeasurePreserving (Prod.snd : Tree.Quad → T) volume volume := measurePreserving_snd
  filter_upwards [(d.switch_pres.comp lp).quasiMeasurePreserving.ae hf,
    (lp.comp d.coupling_pres).quasiMeasurePreserving.ae hf,
    (d.switch_pres.comp rp).quasiMeasurePreserving.ae hf] with v h₁ h₂ h₃
  rcases v with ⟨x,i,j,y⟩
  let i' := if x∈A ∨ j∉B then ρ i else i
  let j' := choose A ρ i j
  change Free A B ρ h (ρ x,choose A ρ x i,j) at h₁
  change Free A B ρ h (ρ x,i',j') at h₂
  change Free A B ρ h (ρ i,j',y) at h₃
  change h (ρ x,choose A ρ x i,j)=h (ρ x,i',j') ∧ h (ρ i,j',y)=h (i',j',y)
  have hj : j'∈B ↔ j∈B := by
    unfold j' choose
    split <;> simp only [d.superset d.cb]
  constructor
  · have hJ : h (ρ x,choose A ρ x i,j)=h (ρ x,choose A ρ x i,j') := by
      by_cases hi : i∈A
      · have hm : choose A ρ x i∈A := by
          unfold choose
          split <;> simp only [d.superset d.ca,hi]
        rw [show j'=ρ j from ite_eq_left hi]
        exact (h₁.right hm).symm
      rw [show j'=j from ite_eq_right hi]
    refine hJ.trans ?_
    by_cases hx : x∈A
    · simp [choose,i',hx]
    rw [choose,ite_eq_right hx]
    by_cases hy : j∈B
    · simp [i',hx,hy]
    have hm : h (ρ x,ρ i',j')=h (ρ x,i',j') :=
      h₂.middle (mt (d.superset d.ca _).mp hx) (mt hj.mp hy)
    rwa [show ρ i'=i from by simp [i',hy,d.inv _]] at hm
  by_cases hi : x∈A ∨ j∉B
  · rw [show i'=ρ i from ite_eq_left hi]
  have hm : h (ρ (ρ i),j',y)=h (ρ i,j',y) := h₃.left (hj.mpr (of_not_not fun h => hi (.inr h)))
  rw [d.inv] at hm
  rw [show i'=i from ite_eq_right hi,hm]

theorem Gates.best (hh : Measurable h) (ho : Tree.Best 1 (event h))
    (hf : ∀ᵐ v:T, Free A B ρ h v) : Tree.Best 1 (event (h ∘ switch A ρ)) := by
  have hm : Tree.M (event (h ∘ switch A ρ)) = Tree.M (event h) :=
    d.switch_pres.measureReal_preimage (event_meas hh).nullMeasurableSet
  have hj : Tree.J (event (h ∘ switch A ρ)) = Tree.J (event h) := by
    apply Eq.trans _ (d.coupling_pres.measureReal_preimage
      (Tree.both_meas (event_meas hh)).nullMeasurableSet)
    apply measureReal_congr
    filter_upwards [d.pair_law hf] with v hv
    exact and_congr (iff_of_eq (congrArg (· = true) hv.1))
      (iff_of_eq (congrArg (· = true) hv.2))
  intro e he
  rw [hm,hj]
  exact ho e he

#print axioms Gates.best
end Colouring.Continuum.Residual.Arms
