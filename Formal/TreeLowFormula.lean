module

public import TreeLowCounts

@[expose] public section


/-! F04. Marginal and joint moments after inserting any nonnegative
amount of initial mass, in the unnormalized measure. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Collapse
open Colouring.Tree

variable {f : Rule} {s : I} {τ : ℝ}

def lowMean (f : Rule) (s : I) (α : ℝ) :=
  ∫ p, power₃ (lowWeight f s α) p * bits f p
def lowJoint (f : Rule) (s : I) (α : ℝ) :=
  ∫ p, power₄ (lowWeight f s α) p * coll f p
def U (f : Rule) := (q f:ℝ)*(1-(q f:ℝ)) - (area f-commonArea f)
def V (f : Rule) := (t f:ℝ)*(1-(t f:ℝ))
def M₀ (f : Rule) (τ : ℝ) := ((t f:ℝ)-(1-τ))*commonArea f +
  ((q f:ℝ)-(1-τ))*area (flipOuter f) - penalty f τ

lemma blow (f : Rule) (s : I) (α : ℝ) : Bounded (low f s α) :=
  (Bounded.const _).mul (bstart s)

lemma bleftTerm (ha : Alternating f) (s : I) (α : ℝ) : Bounded (leftTerm f s α) :=
  (((bLowWeight f s α).comp measurable_fst).mul ((bLowWeight f s α).comp measurable_snd)).indicator
    (exL_meas ha s)

lemma bpower₃ {g : I → ℝ} (hg : Bounded g) : Bounded (power₃ g) :=
  (hg.comp measurable_fst).mul ((hg.comp measurable_snd.fst).mul (hg.comp measurable_snd.snd))

lemma bpower₄ {g : I → ℝ} (hg : Bounded g) : Bounded (power₄ g) :=
  (hg.comp measurable_fst).mul ((bpower₃ hg).comp measurable_snd)

lemma low_mass (a : Onset τ f) (hs : (s:ℝ) = 1-τ) (α : ℝ) :
    (∫ x, low f s α x) = (t f:ℝ)+α := by
  unfold low; rw [integral_const_mul,start_val,
    div_mul_cancel₀ _ (show (0:ℝ) < s from s_pos a hs).ne']

lemma left_mass (a : Onset τ f) (hs : (s:ℝ) = 1-τ) (α : ℝ) :
    (∫ p, leftTerm f s α p) = U f + (1-(q f:ℝ))*α := by
  unfold leftTerm
  rw [integral_indicator (exL_meas a.alt s)]
  exact exL_area a hs α

lemma low_mean_count (a : Onset τ f) (hs : (s:ℝ) = 1-τ) (α : ℝ) :
    lowMean f s α = (∫ p, power₃ (old f) p*bits f p) +
      ((t f:ℝ)+α)*(U f+(1-(q f:ℝ))*α) + (1-(t f:ℝ))*(((t f:ℝ)+α)*(1+α)) := by
  have i₁ := (bpower₃ (bOld f)).mul (bbits a.meas)
  have i₂ : Bounded (fun p : T => low f s α p.1*leftTerm f s α p.2) :=
    ((blow f s α).comp measurable_fst).mul ((bleftTerm a.alt s α).comp measurable_snd)
  have i₃ : Bounded (fun p : T => old f p.1*(low f s α p.2.1*lowWeight f s α p.2.2)) :=
    ((bOld f).comp measurable_fst).mul (((blow f s α).comp measurable_snd.fst).mul
      ((bLowWeight f s α).comp measurable_snd.snd))
  rw [lowMean,integral_congr_ae (mean_terms a hs α),integral_add (i₁.add i₂).int i₃.int,
    integral_add i₁.int i₂.int,Measure.volume_eq_prod,
    integral_prod_mul (low f s α) (leftTerm f s α),
    integral_prod_mul (old f) (fun p : I × I => low f s α p.1*lowWeight f s α p.2),
    left_mass a hs,Measure.volume_eq_prod,integral_prod_mul (low f s α) (lowWeight f s α),
    low_mass a hs,old_mass,lowWeight_mass a hs]

lemma low_joint_count (a : Onset τ f) (hs : (s:ℝ) = 1-τ) (α : ℝ) :
    lowJoint f s α = (∫ p, power₄ (old f) p*coll f p) +
      (1-(t f:ℝ))*(((t f:ℝ)+α)*(U f+(1-(q f:ℝ))*α)) := by
  have i₁ := (bpower₄ (bOld f)).mul (bcoll a.meas)
  have i₂ : Bounded (fun p : Tree.Quad => old f p.1*(low f s α p.2.1*leftTerm f s α p.2.2)) :=
    ((bOld f).comp measurable_fst).mul (((blow f s α).comp measurable_snd.fst).mul
      ((bleftTerm a.alt s α).comp measurable_snd.snd))
  rw [lowJoint,integral_congr_ae (joint_terms a hs α),integral_add i₁.int i₂.int,
    Measure.volume_eq_prod,
    integral_prod_mul (old f) (fun p : T => low f s α p.1*leftTerm f s α p.2),
    Measure.volume_eq_prod,integral_prod_mul (low f s α) (leftTerm f s α),
    low_mass a hs,left_mass a hs,old_mass]

theorem low_mean (a : Onset τ f) (hs : (s:ℝ) = 1-τ) (α : ℝ) :
    lowMean f s α = m f s + (1-(q f:ℝ)*(t f:ℝ)+U f+V f)*α +
      (2-(q f:ℝ)-(t f:ℝ))*α^2 := by
  have he : m f s = lowMean f s 0 := by rw [lowMean,lowWeight_zero]; rfl
  rw [he,low_mean_count a hs,low_mean_count a hs,V]
  ring

theorem low_joint (a : Onset τ f) (hs : (s:ℝ) = 1-τ) (α : ℝ) :
    lowJoint f s α = j f s + ((1-(t f:ℝ))*U f+(1-(q f:ℝ))*V f)*α +
      (1-(t f:ℝ))*(1-(q f:ℝ))*α^2 := by
  have he : j f s = lowJoint f s 0 := by rw [lowJoint,lowWeight_zero]; rfl
  rw [he,low_joint_count a hs,low_joint_count a hs,V]
  ring

theorem low_gain (a : Onset τ f) (hs : (s:ℝ) = 1-τ) (α : ℝ) :
    τ*lowMean f s α-lowJoint f s α =
      τ*m f s-j f s+(τ+M₀ f τ)*α+base f τ*α^2 := by
  have hb := congrArg (· * α) a.bottom_eq
  rw [low_mean a hs,low_joint a hs]
  unfold M₀ base U V q t
  linarith only [hb]

end Colouring.Continuum.Collapse
#print axioms Colouring.Continuum.Collapse.low_mean
#print axioms Colouring.Continuum.Collapse.low_gain
