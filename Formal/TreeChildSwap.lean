module

public import TreeChildTurn

@[expose] public section


/-! W03. The simultaneous change of variables on two windows.
The conditional maps also preserve mass in the untouched strips. -/
open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Residual.Arms

structure Gates (S A B : Set I) (ρ : I → I) : Prop extends Turn S ρ where
  ma : MeasurableSet A
  mb : MeasurableSet B
  ca : S ⊆ A
  cb : S ⊆ B

def choose (A : Set I) (ρ : I → I) (x i : I) := if x∈A then ρ i else i
def switch (A : Set I) (ρ : I → I) (v : T) : T := (ρ v.1,choose A ρ v.1 v.2.1,v.2.2)
def coupling (A B : Set I) (ρ : I → I) (p : Tree.Quad) : Tree.Quad :=
  (ρ p.1, if p.1∈A ∨ p.2.2.1∉B then ρ p.2.1 else p.2.1, choose A ρ p.2.1 p.2.2.1,p.2.2.2)

variable {S A B : Set I} {ρ : I → I} (d : Gates S A B ρ)

private theorem pres_if {X : Type} [MeasureSpace X] {u : X → X}
    (hu : MeasurePreserving u volume volume) {P : X → Prop} [DecidablePred P]
    (hp : MeasurableSet {p | P p}) (he : ∀ x, P (u x) ↔ P x) :
    MeasurePreserving (fun x => if P x then u x else x) volume volume := by
  let v := fun x => if P x then u x else x
  have hm : Measurable v := Measurable.ite hp hu.measurable measurable_id
  refine ⟨hm,?_⟩
  ext A hA
  let B := {x | P x}
  have eq : v ⁻¹' A = (u ⁻¹' (A ∩ B)) ∪ (A ∩ Bᶜ) := by
    ext x
    simp only [v,B,mem_preimage,mem_union,mem_inter_iff,mem_compl_iff,mem_ofPred_eq,he]
    split <;> simp_all
  have hd : Disjoint (u ⁻¹' (A ∩ B)) (A ∩ Bᶜ) :=
    disjoint_left.mpr fun x hx hx' => hx'.2 ((he x).mp hx.2)
  rw [Measure.map_apply hm hA,eq,measure_union hd (hA.inter hp.compl),
    hu.measure_preimage (hA.inter hp).nullMeasurableSet]
  exact measure_inter_add_sdiff A hp

include d
theorem Gates.switch_pres : MeasurePreserving (switch A ρ) volume volume := by
  have hp := pres_if (u := fun p : T => (p.1,ρ p.2.1,p.2.2))
    ((MeasurePreserving.id volume).prod (d.mp.prod (MeasurePreserving.id volume)))
    (P := fun p : T => p.1 ∈ A) (d.ma.preimage measurable_fst) (fun _ => Iff.rfl)
  have he : switch A ρ = (Prod.map ρ (id : I × I → I × I)) ∘
      (fun p : T => if p.1 ∈ A then (p.1,ρ p.2.1,p.2.2) else p) := by
    funext p
    by_cases h : p.1∈A <;> simp [switch,choose,h,Prod.map_apply] <;> rfl
  rw [he]
  exact (d.mp.prod (MeasurePreserving.id volume)).comp hp

theorem Gates.coupling_pres :
    MeasurePreserving (coupling A B ρ) volume volume := by
  let u := fun p : Tree.Quad => if p.2.1∈A then
    (p.1,p.2.1,ρ p.2.2.1,p.2.2.2) else p
  let v := fun p : Tree.Quad => if p.1∈A ∨ p.2.2.1∉B then
    (p.1,ρ p.2.1,p.2.2) else p
  have hu : MeasurePreserving u volume volume :=
    pres_if (u := fun p : Tree.Quad => (p.1,p.2.1,ρ p.2.2.1,p.2.2.2))
      ((MeasurePreserving.id volume).prod ((MeasurePreserving.id volume).prod
      (d.mp.prod (MeasurePreserving.id volume)))) (P := fun p : Tree.Quad => p.2.1∈A)
      (d.ma.preimage measurable_snd.fst) (fun _ => Iff.rfl)
  have hv : MeasurePreserving v volume volume :=
    pres_if (u := fun p : Tree.Quad => (p.1,ρ p.2.1,p.2.2))
      ((MeasurePreserving.id volume).prod
      (d.mp.prod (MeasurePreserving.id volume)))
      (P := fun p : Tree.Quad => p.1∈A ∨ p.2.2.1∉B)
      ((d.ma.preimage measurable_fst).union
        (d.mb.compl.preimage (show Measurable (fun p : Tree.Quad => p.2.2.1) by fun_prop)))
      (fun _ => Iff.rfl)
  have he : coupling A B ρ = Prod.map ρ (id : T → T) ∘ v ∘ u := by
    funext p
    by_cases h : p.2.1∈A <;> by_cases k : p.1∈A ∨ p.2.2.1∉B <;>
      simp [coupling,u,v,choose,h,k,d.superset d.cb,Prod.map_apply] <;> rfl
  rw [he]
  exact (d.mp.prod (MeasurePreserving.id volume)).comp (hv.comp hu)

#print axioms Gates.coupling_pres
end Colouring.Continuum.Residual.Arms
