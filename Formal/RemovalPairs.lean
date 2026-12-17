module

public import Removal
public import SharpPairs

@[expose] public section


open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Removal
open Colouring.Tree

def retained (g : Event) (s : I) := g ∩ (Ioc s 1 ×ˢ Ioc s 1 ×ˢ Ioc s 1)
def lpair (s q : I) : Event := Iic s ×ˢ Iic s ×ˢ Ioi q
def rpair (s t : I) : Event := Ioi t ×ˢ Iic s ×ˢ Iic s
def midpair (s q t : I) : Set Tree.Quad := Ioi t ×ˢ Iic s ×ˢ Iic s ×ˢ Ioi q
def quadField (v : Set Tree.Quad) (x : Q) := v.indicator (1 : Tree.Quad → ℝ) (order4 x)

private lemma mean_count (A B C D E F : Prop) [Decidable A] [Decidable B] [Decidable C]
    [Decidable D] [Decidable E] [Decidable F]
    (hac : A → C → ¬D) (he : A → B → (D ↔ E)) (hf : B → C → (D ↔ F)) :
    (if D ∧ ¬A ∧ ¬B ∧ ¬C then (1:ℝ) else 0) =
      (if D then 1 else 0) - ((if A then 1 else 0)*(if D then 1 else 0) +
        (if B then 1 else 0)*(if D then 1 else 0) + (if C then 1 else 0)*(if D then 1 else 0))
        + (if A ∧ B ∧ E then 1 else 0) + (if F ∧ B ∧ C then 1 else 0) := by
  by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> simp [a,b,c] <;> grind

private lemma joint_count (A B C D E F : Prop) [Decidable A] [Decidable B] [Decidable C]
    [Decidable D] [Decidable E] [Decidable F]
    (hout : A ∨ D → ¬E) (hpair : B → C → (E ↔ F)) :
    (if E ∧ ¬A ∧ ¬B ∧ ¬C ∧ ¬D then (1:ℝ) else 0) =
      (if E then 1 else 0) - ((if A then 1 else 0)*(if E then 1 else 0) +
        (if B then 1 else 0)*(if E then 1 else 0) + (if C then 1 else 0)*(if E then 1 else 0)
        + (if D then 1 else 0)*(if E then 1 else 0))
        + (if B ∧ C ∧ F then 1 else 0) := by
  by_cases e : E <;> simp [e] at * <;> grind

variable {f : Rule} {τ : ℝ} {s : I}

def Flat (f : Rule) (s : I) : Prop :=
  ∀ᵐ i : I, 0 < i → i < s → upperTrace f i = lowerCut f

private lemma join (a b c d e g : Prop) :
      ((a ∧ b ∧ c ∧ d) ∧ (e ∧ c ∧ d ∧ g)) ↔ ((a ∧ e) ∧ b ∧ c ∧ d ∧ g) := by tauto
private lemma order (a b c d : Prop) : (a ∧ b ∧ c ∧ d) ↔ (b ∧ c ∧ a ∧ d) := by tauto

set_option maxHeartbeats 600000 in
lemma formulas (a : Onset τ f) (hs : (s:ℝ) = 1-τ) (hL : Flat f s) (hR : Flat (flipOuter f) s) :
    let g := event f
    let q := lowerCut f
    let t := lowerCut (flipOuter f)
    ∀ᵐ x : Q,
      meanField (retained g s) x = meanField g x - meanCost (Iic s) g x +
        meanField (lpair s q) x + meanField (rpair s t) x ∧
      jointField (retained g s) x = jointField g x - jointCost (Iic s) g x +
        quadField (midpair s q t) x := by
  have hn (i : Fin 4) (b : I) : ∀ᵐ x : Q, x i ≠ b :=
    (show MeasurePreserving (fun x : Q => x i) volume volume from measurePreserving_eval _ i).quasiMeasurePreserving.tendsto_ae.eventually (volume.ae_ne b)
  have hp := low_pairs a hs hL hR
  filter_upwards [hn 0 s,hn 1 s,hn 2 0,hn 3 s,exterior_product_zero a.alt a.response,
    (window 3).quasiMeasurePreserving.tendsto_ae.eventually hp,
    tail_pres.quasiMeasurePreserving.tendsto_ae.eventually hp] with x h0 h1 h2 h3 hout hf hb
  let q := lowerCut f
  let t := lowerCut (flipOuter f)
  let u := f (x 0,x 1,x 2) = true
  let v := f (x 1,x 2,x 3) = true
  have ha (j : Fin 4) (h : x j ≠ s) (e : x j ≤ s) : (x j:ℝ) < 1-τ := by
    rw [← hs]
    exact (show x j < s from lt_of_le_of_ne e h)
  have h13 (i : x 1 ≤ s) (j : x 3 ≤ s) : ¬v := by
    have hq : s < lowerCut f := show (s:ℝ) < _ by rw [hs]; exact a.cuts.2.2.1
    have h := a.cuts.2.2.2.2.2.1 _ _ (ha 1 h1 i) (j.trans_lt hq)
    exact fun e => (threshold_pos a.alt (lt_of_le_of_ne (x 2).2.1 h2.symm) e).ne h.symm
  have h12 (i : x 1 ≤ s) (j : x 2 ≤ s) : v ↔ q < x 3 := (hb j).1 i
  have h23 (i : x 2 ≤ s) (j : x 3 ≤ s) : v ↔ t < x 1 := (hb i).2 j
  have hmid (i : x 1 ≤ s) (j : x 2 ≤ s) : (u ∧ v) ↔ (t < x 0 ∧ q < x 3) :=
    and_congr ((hf i).2 j) (h12 i j)
  have out : x 0 ≤ s ∨ x 3 ≤ s → ¬ (u ∧ v) := fun h =>
    hout (h.imp (ha 0 h0) (ha 3 h3))
  have hm := mean_count _ _ _ _ _ _ h13 h12 h23
  have hj := joint_count _ _ _ _ _ _ out hmid
  have top (i : Fin 4) : x i ≤ 1 := (x i).2.2
  constructor
  · by_cases hv : f (x 1,x 2,x 3) = true <;>
      simpa only [meanField,retained,meanCost,Fin.sum_univ_three,marginal,mask,lpair,rpair,indicator,
      mem_inter_iff,mem_prod,mem_Ioc,mem_Iic,mem_Ioi,top,and_true,
      not_le,Pi.one_apply,event,mem_ofPred_eq,q,t,v,hv,ite_true,ite_false] using! hm
  · have eq : (t < x 0 ∧ x 1 ≤ s ∧ x 2 ≤ s ∧ q < x 3) ↔
        (x 1 ≤ s ∧ x 2 ≤ s ∧ (t < x 0 ∧ q < x 3)) := order _ _ _ _
    simp only [jointField,retained,jointCost,Fin.sum_univ_four,marginal,mask,quadField,midpair,
      indicator,mem_inter_iff,mem_prod,mem_Ioc,mem_Iic,mem_Ioi,Pi.one_apply,
      both,mem_preimage,order4,left,event,mem_ofPred_eq,top,and_true,join]
    dsimp only [t,q] at eq
    simp only [eq]
    simpa only [u,v,t,q,not_le] using! hj

end Colouring.Continuum.Removal
