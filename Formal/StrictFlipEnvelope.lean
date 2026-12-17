module

public import StrictFlipMass
public import CompactCut

@[expose] public section

/-!
Z02. The threshold after the simultaneous flip is the maximum of the old
threshold and the two inverse zero-degree sections.
-/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

def inverseD (f : Rule) (y : I) := volume.real {b : I | (outDeg f (b,y):ℝ) = 0}
def inverseN (f : Rule) (x : I) := volume.real {b : I | (inDeg f (x,b):ℝ) = 0}

private lemma lower_union {U V : Set I} (hu : IsLowerSet U) (hv : IsLowerSet V) :
    volume.real (U ∪ V) = max (volume.real U) (volume.real V) := by
  by_cases h : U ⊆ V
  · rw [union_eq_self_of_subset_left h, max_eq_right (measureReal_mono h)]
  · obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp h
    have e : V ⊆ U := by
      intro y hy
      rcases le_total x y with hxy|hyx
      · exact (hx' (hv hxy hy)).elim
      · exact hu hyx hx
    rw [union_eq_self_of_subset_right e,max_eq_left (measureReal_mono e)]

variable {f : Rule}

theorem flip_bits (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    ∀ᵐ x : T, flipTies f x = true ↔ f x = true ∨
      (outDeg f x.2:ℝ) = 0 ∨ (inDeg f (x.1,x.2.1):ℝ) = 0 := by
  have e := strict_response hf h
  norm_num at e
  filter_upwards [e,endpoint_ties hf ha (minimal_best hf h)] with x he ht
  simp only [flipTies,ite_eq_left_iff, Bool.false_eq_true, imp_false,not_not,he]
  have u : incident f x = (inDeg f (x.1,x.2.1):ℝ) + outDeg f x.2 := rfl
  constructor
  · intro l
    rcases l.eq_or_lt with l|l
    · exact Or.inr ((ht l).imp (fun e => e.2) (fun e => e.1))
    · exact Or.inl l
  · rintro (l|l|l)
    · exact l.le
    · linarith only [u,l,(inDeg f (x.1,x.2.1)).2.2]
    · linarith only [u,l,(outDeg f x.2).2.2]

theorem flip_envelope (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    ∀ᵐ p : I × I, (threshold (flipTies f) p:ℝ) =
      max (threshold f p:ℝ) (max (inverseD f p.2) (inverseN f p.1)) := by
  have w : MeasurePreserving (fun x : (I × I) × I => (x.1.1,x.2,x.1.2)) volume volume :=
    ((MeasurePreserving.id volume).prod Measure.measurePreserving_swap).comp volume_preserving_prodAssoc
  have e := w.quasiMeasurePreserving.ae (flip_bits hf ha h)
  rw [Measure.volume_eq_prod] at e
  filter_upwards [Measure.ae_ae_of_ae_prod e] with p hp
  let A := {b | f (p.1,b,p.2) = true}
  let B := {b | (outDeg f (b,p.2):ℝ) = 0}
  let C := {b | (inDeg f (p.1,b):ℝ) = 0}
  have ma : IsLowerSet A := by
    intro c b hbc hc
    exact top_unique ((show (⊤:Bool) = f (p.1,c,p.2) from Eq.symm hc).le.trans
      (ha le_rfl hbc le_rfl))
  have mb : IsLowerSet B := by
    intro c b hbc hc
    have u : outDeg f (b,p.2) ≤ outDeg f (c,p.2) := mass_mono fun l => ha hbc le_rfl le_rfl
    exact le_antisymm (le_trans (show (outDeg f (b,p.2):ℝ) ≤ outDeg f (c,p.2) from u)
      (le_of_eq hc)) (outDeg f (b,p.2)).2.1
  have mc : IsLowerSet C := by
    intro c b hbc hc
    have u : inDeg f (p.1,b) ≤ inDeg f (p.1,c) := mass_mono fun l => ha le_rfl le_rfl hbc
    exact le_antisymm (le_trans (show (inDeg f (p.1,b):ℝ) ≤ inDeg f (p.1,c) from u)
      (le_of_eq hc)) (inDeg f (p.1,b)).2.1
  have eq : {b | flipTies f (p.1,b,p.2) = true} =ᵐ[volume] A ∪ (B ∪ C) :=
    hp
  change volume.real {b | flipTies f (p.1,b,p.2) = true} =
    max (volume.real A) (max (volume.real B) (volume.real C))
  rw [measureReal_congr eq,lower_union ma (mb.union mc),lower_union mb mc]

#print axioms flip_envelope
end Colouring.Continuum
