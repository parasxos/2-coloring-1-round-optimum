module

public import DeleteIntegrals

@[expose] public section


open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Removal
open Colouring.Tree Collapse

private lemma tri (A B C E : Prop) [Decidable A] [Decidable B] [Decidable C] [Decidable E]
    (h : E → A → C → B) :
    (if E ∧ ¬A ∧ ¬B ∧ ¬C then (1:ℝ) else 0) =
      (if E then 1 else 0) - ((if A then 1 else 0)*(if E then 1 else 0) +
        (if B then 1 else 0)*(if E then 1 else 0) + (if C then 1 else 0)*(if E then 1 else 0))
        + ((if A ∧ B then 1 else 0)*(if E then 1 else 0) +
          (if B ∧ C then 1 else 0)*(if E then 1 else 0)) := by
  by_cases e : E <;> simp [e] at *; grind

private lemma quad (A B C D E : Prop) [Decidable A] [Decidable B] [Decidable C]
    [Decidable D] [Decidable E] (h : E → A → C → B) (k : E → B → D → C) :
    (if E ∧ ¬A ∧ ¬B ∧ ¬C ∧ ¬D then (1:ℝ) else 0) =
      (if E then 1 else 0) - ((if A then 1 else 0)*(if E then 1 else 0) +
        (if B then 1 else 0)*(if E then 1 else 0) + (if C then 1 else 0)*(if E then 1 else 0)
        + (if D then 1 else 0)*(if E then 1 else 0)) +
      ((if A ∧ B then 1 else 0)*(if E then 1 else 0) +
        (if B ∧ C then 1 else 0)*(if E then 1 else 0) +
        (if C ∧ D then 1 else 0)*(if E then 1 else 0)) +
      (if E ∧ A ∧ ¬B ∧ ¬C ∧ D then 1 else 0) := by
  by_cases e : E <;> simp [e] at *; grind

def no_peak (f : Rule) (s : I) := ∀ᵐ p : T, f p = true → p.1 ≤ s → p.2.2 ≤ s → p.2.1 ≤ s

variable {f : Rule} {s : I} {τ : ℝ}

theorem no_peak_of (ha : Alternating f) (hr : ∀ᵐ p : T, f p = true → incident f p < τ)
    (hs : 2*(s:ℝ) ≤ 2-τ) : no_peak f s := by
  filter_upwards [peak_exclusion ha hr] with p hp
  intro h hx hy
  by_contra! h'
  have e := hp (hx.trans h'.le) (hy.trans h'.le)
    (by linarith only [hs,show (p.1:ℝ) ≤ s from hx,show (p.2.2:ℝ) ≤ s from hy])
  simp [h] at e

private lemma join (a b c d e g : Prop) :
    ((a ∧ b ∧ c ∧ d) ∧ (e ∧ c ∧ d ∧ g)) ↔ ((a ∧ e) ∧ b ∧ c ∧ d ∧ g) := by tauto

lemma coll_eq (f : Rule) (p : Tree.Quad) :
    coll f p = (both (event f)).indicator (1 : Tree.Quad → ℝ) p := by
  by_cases h : left p ∈ event f <;> by_cases k : p.2 ∈ event f <;>
    simp [coll,bits,both,indicator,h,k]

set_option maxHeartbeats 600000 in
theorem count (hp : no_peak f s) :
    let g := event f
    ∀ᵐ x : Q,
      meanField (retained g s) x = meanField g x - meanCost (Iic s) g x +
        mf s f (x 1,x 2,x 3) ∧
      jointField (retained g s) x = jointField g x - jointCost (Iic s) g x +
        jf s f (order4 x) + quadField (separated f s) x := by
  filter_upwards [(window 3).quasiMeasurePreserving.tendsto_ae.eventually hp,
    tail_pres.quasiMeasurePreserving.tendsto_ae.eventually hp] with x hl hr
  let u := f (x 0,x 1,x 2) = true
  let v := f (x 1,x 2,x 3) = true
  have hm := tri (x 1 ≤ s) (x 2 ≤ s) (x 3 ≤ s) v hr
  have hj := quad (x 0 ≤ s) (x 1 ≤ s) (x 2 ≤ s) (x 3 ≤ s) (u ∧ v)
    (fun h => hl h.1) (fun h => hr h.2)
  have top (i : Fin 4) : x i ≤ 1 := (x i).2.2
  constructor
  · by_cases hv : f (x 1,x 2,x 3) = true <;> simpa only [meanField,retained,meanCost,Fin.sum_univ_three,marginal,mask,indicator,
      mem_inter_iff,mem_prod,mem_Ioc,mem_Iic,top,and_true,not_le,Pi.one_apply,
      event,mem_ofPred_eq,v,mf,first,last,low,block,bits,hv,ite_false,ite_true] using! hm
  · simpa only [jointField,retained,jointCost,Fin.sum_univ_four,marginal,mask,quadField,
      jf,coll_eq,separated,first,last,low,block,indicator,mem_inter_iff,mem_prod,
      mem_Ioc,mem_Iic,mem_Ioi,Pi.one_apply,both,mem_preimage,order4,left,event,
      mem_ofPred_eq,top,and_true,join,not_le,u,v] using! hj

end Colouring.Continuum.Removal
