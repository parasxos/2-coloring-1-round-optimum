module

public import TreeWeightedUpper
public import SharpProjectionBand
public import StrictPlateauData

@[expose] public section


/-! W06. Pass from the interior insertion equation to both endpoints.
The selected incoming interface contributes at the upper endpoint
because every row below the cut has positive length almost everywhere. -/

open MeasureTheory Set Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Colouring.Tree

def selected (f : Rule) := {p : I × I | (inDeg f p:ℝ) = 1}
def premium (f : Rule) (a z c : ℝ) (i : I) :=
  a*z*c*(Action.row (selected f) i+Action.col (selected f) i)+
    z^2*c*(Iio (lowerCut f)).indicator (1:I→ℝ) i

variable {f : Rule} {a z c τ d : ℝ} {r : I}

lemma inactive (ha : Alternating f) {i : I} (hi : lowerCut f < i) :
    Action.row (selected f) i = 0 := by
  refine measureReal_mono_null (s₂:=({1}:Set I)) ?_ ?_
  · intro j hj
    by_contra hn
    have hh : j<1 := lt_of_le_of_ne j.2.2 hn
    exact hi.not_ge ((le_lowerTrace_of_inDeg_one ha hj).trans (lower_le_cut hh))
  rw [measureReal_def,measure_singleton,ENNReal.toReal_zero]

lemma col_limit (ha : Alternating f)
    (hp : ∀ᵐ i, i<lowerCut f → 0<Action.row (selected f) i)
    {v : ℕ → I} (hv : ∀ n, v n<1) (ht : Tendsto v atTop (𝓝 1)) :
    Tendsto (fun n => Action.col (selected f) (v n)) atTop (𝓝 (q f)) := by
  have he (n) : Action.col (selected f) (v n) = (lowerTrace f (v n):ℝ) :=
    inBand_one ha _
  simp_rw [he]
  refine tendsto_order.mpr ⟨?_,fun u hu => Eventually.of_forall fun n =>
    lt_of_le_of_lt (show (lowerTrace f (v n):ℝ) ≤ q f from lower_le_cut (hv n)) hu⟩
  intro u hu
  rcases lt_or_ge u 0 with h|h
  · exact Eventually.of_forall fun n => h.trans_le (lowerTrace f (v n)).2.1
  obtain ⟨i,hi,hi',he⟩ := regular_between h hu (lowerCut f).2.2 hp
  have hn : volume {y | (i,y)∈selected f} ≠ 0 :=
    fun h => (he hi').ne' ((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr h)
  obtain ⟨y,hy,hy'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hn
    (ae_restrict_of_ae (volume.ae_ne (1:I)))
  filter_upwards [ht.eventually (lt_mem_nhds (lt_of_le_of_ne y.2.2 hy'))] with n hn
  exact hi.trans_le (show (i:ℝ) ≤ lowerTrace f (v n) from
    (le_lowerTrace_of_inDeg_one ha hy).trans (lowerTrace_mono ha hn.le))

def Stationary (f : Rule) (τ a z c d : ℝ) :=
  ∀ᵐ x, a^3*actionScore τ f (actions f x)+premium f a z c x = d

theorem upper_charge (hf : Measurable f) (ha : Alternating f)
    (hp : ∀ᵐ i, i<lowerCut f → 0<Action.row (selected f) i) (hq : lowerCut f<1)
    (hs : Stationary f τ a z c d) :
    a^3*actionScore τ f (Tree.top f)+a*z*c*q f=d := by
  obtain ⟨v,hv,ht,he⟩ := Action.sample_high (show ∀ᵐ x,
    a^3*actionScore τ f (actions f x)+premium f a z c x = d from hs)
  have ht' : Tendsto v atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hv⟩
  have hlim := (((top_lim τ hf ha).comp ht').const_mul (a^3)).add
    ((col_limit ha hp hv ht).const_mul (a*z*c))
  refine tendsto_nhds_unique hlim (tendsto_nhds_of_eventually_eq ?_)
  filter_upwards [ht.eventually (lt_mem_nhds hq)] with n hn
  simpa only [premium,inactive ha hn,zero_add,indicator_of_notMem
    (show v n∉Iio (lowerCut f) from hn.not_gt),mul_zero,add_zero,Function.comp_apply] using he n

theorem lower_charge (hf : Measurable f) (ha : Alternating f)
    (hr : 0<r) (hq : r≤lowerCut f)
    (hp : ∀ᵐ i, i<r → Action.row (selected f) i = 1-q f ∧ Action.col (selected f) i = 0)
    (hs : Stationary f τ a z c d) :
    a^3*actionScore τ f (Tree.bottom f)+a*z*c*(1-q f)+z^2*c=d := by
  obtain ⟨v,hv,ht,he⟩ := sample_centers (hp.and (show ∀ᵐ x,
    a^3*actionScore τ f (actions f x)+premium f a z c x = d from hs))
  have ht' : Tendsto v atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hv⟩
  have hlim := ((((bottom_lim τ hf ha).comp ht').const_mul (a^3)).add_const
    (a*z*c*(1-q f))).add_const (z^2*c)
  refine tendsto_nhds_unique hlim (tendsto_nhds_of_eventually_eq ?_)
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with n hn
  obtain ⟨h₁,h₂⟩ := (he n).1 hn
  simpa only [premium,h₁,h₂,add_zero,indicator_of_mem
    (show v n∈Iio (lowerCut f) from hn.trans_le hq),Pi.one_apply,mul_one,
    Function.comp_apply,add_assoc] using (he n).2

#print axioms upper_charge
#print axioms lower_charge
end Colouring.Continuum.WeightedLayer
