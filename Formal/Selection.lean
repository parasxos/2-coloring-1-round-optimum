module

public import Mean
public import Compact
public import Bridge

@[expose] public section


open MeasureTheory Set Filter Topology
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

def point (f : Rule) : ℝ × ℝ := (agreement volume f, mean f)
def region : Set (ℝ × ℝ) := {x | ∃ f : Rule, Measurable f ∧ Alternating f ∧ point f = x}

theorem compact_region : IsCompact region := by
  apply isCompact_iff_isSeqCompact.mpr
  intro x hx
  change ∀ n, ∃ f : Rule, Measurable f ∧ Alternating f ∧ point f = x n at hx
  choose f hf ha he using hx
  obtain ⟨φ,g,hφ,hg,hag,h⟩ := compact f hf ha
  refine ⟨point g, ⟨g,hg,hag,rfl⟩, φ,hφ,?_⟩
  have hc : Converges (f ∘ φ) g := h
  have hm : ∀ n, Measurable ((f ∘ φ) n) := fun n => hf _
  rw [show x = point ∘ f from (funext he).symm]
  exact (agreement_lim hm hc).prodMk_nhds (mean_lim hm hg hc)

def tilt (t : ℝ) (x : ℝ × ℝ) := x.1 + t * (x.2 - 1/2)
def admissible (f : Rule) := NullMeasurable f (volume : Measure (I × I × I))

/-- Select the smallest one-mass among *all* optimal rules at any tilt. -/
theorem selection (t : ℝ) :
    ∃ g : Rule, Measurable g ∧ Alternating g ∧
      (∀ f, admissible f → tilt t (point g) ≤ tilt t (point f)) ∧
      (∀ f, admissible f → tilt t (point f) = tilt t (point g) → mean g ≤ mean f) := by
  have hn : region.Nonempty := ⟨_, fun _ => false, measurable_const,
    fun _ _ _ _ _ _ _ _ _ => le_rfl, rfl⟩
  have ht : Continuous (tilt t) := by unfold tilt; fun_prop
  obtain ⟨x,hx,hmin⟩ := compact_region.exists_isMinOn hn ht.continuousOn
  have hs := compact_region.inter_right (isClosed_eq ht (continuous_const (y := tilt t x)))
  obtain ⟨y,⟨hy,he⟩,hm⟩ := hs.exists_isMinOn ⟨x,hx,rfl⟩ continuous_snd.continuousOn
  obtain ⟨g,hg,ha,rfl⟩ := hy
  change tilt t (point g) = tilt t x at he
  have step (f : Rule) (hf : admissible f) : ∃ z ∈ region,
      z.2 = mean f ∧ tilt t x ≤ tilt t z ∧ tilt t z ≤ tilt t (point f) := by
    obtain ⟨u,hu,hu',hem,hp⟩ := compression hf
    have hu'' : point u ∈ region := ⟨u,hu,hu',rfl⟩
    refine ⟨point u, hu'',hem,hmin hu'',?_⟩
    simp only [tilt,point,hem]
    exact add_le_add_left hp _
  refine ⟨g,hg,ha,?_,?_⟩
  · intro f hf
    obtain ⟨z,_,_,h1,h2⟩ := step f hf
    exact he.le.trans (h1.trans h2)
  · intro f hf e
    obtain ⟨z,hz,he',h1,h2⟩ := step f hf
    rw [← he']
    exact hm (show z ∈ region ∩ {y | tilt t y = tilt t x} from
      ⟨hz, le_antisymm (h2.trans_eq (e.trans he)) h1⟩)

theorem attainment :
    ∃ g : Rule, Measurable g ∧ Alternating g ∧
      IsLeast uniformScores (agreement volume g) ∧
      ∀ f, admissible f → agreement volume f = agreement volume g → mean g ≤ mean f := by
  obtain ⟨g,hg,ha,h₁,h₂⟩ := selection 0
  simp only [tilt, point, zero_mul, add_zero] at h₁ h₂
  refine ⟨g,hg,ha,⟨⟨g,hg.nullMeasurable,rfl⟩,?_⟩,h₂⟩
  rintro _ ⟨f,hf,rfl⟩
  exact h₁ f hf

theorem optimum_attained :
    ∃ g : Rule, Measurable g ∧ Alternating g ∧
      agreement volume g = completedIidOptimum (volume : Measure I) := by
  obtain ⟨g,hg,ha,hl,_⟩ := attainment
  exact ⟨g,hg,ha,hl.csInf_eq.symm⟩
end Colouring.Continuum
#print axioms Colouring.Continuum.compression
#print axioms Colouring.Continuum.selection
#print axioms Colouring.Continuum.attainment
