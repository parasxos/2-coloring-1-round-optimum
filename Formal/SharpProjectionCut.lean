module

public import ZeroBands
public import StrictSaturation
public import SharpLayer

@[expose] public section


/-! P03. The two opposite corner limits agree here by saturation
on a non-null initial square. No exchange of monotone limits is used. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

def upperCut (f : Rule) : ℝ := volume.real {z : I | upperTrace f z < 1}
def noPlateau (f : Rule) (x : I) := ∀ z : I, z < 1 → threshold f (x,z) < 1
def plateauCut (f : Rule) : ℝ := volume.real {x : I | noPlateau f x}

variable {f : Rule}

lemma lower_set_before {S : Set I} (h : IsLowerSet S) {x : I}
    (hx : (x:ℝ) < volume.real S) : x ∈ S := by
  by_contra hn
  have he := measureReal_mono (μ:=volume) (show S ⊆ Iic x from fun _ hy =>
    le_of_not_gt fun h' => hn (h h'.le hy))
  rw [measureReal_def volume (Iic x),unitInterval.volume_Iic,ENNReal.toReal_ofReal x.2.1] at he
  exact hx.not_ge he

lemma lower_set_after {S : Set I} (h : IsLowerSet S) {x : I}
    (hx : volume.real S < (x:ℝ)) : x ∉ S := by
  intro hn
  have he := measureReal_mono (μ:=volume) (show Iic x ⊆ S from fun _ hy => h hy hn)
  rw [measureReal_def volume (Iic x),unitInterval.volume_Iic,ENNReal.toReal_ofReal x.2.1] at he
  exact hx.not_ge he

lemma upperCut_box (f : Rule) : 0 ≤ upperCut f ∧ upperCut f ≤ 1 :=
  ⟨measureReal_nonneg,measureReal_le_one⟩

lemma plateauCut_box (f : Rule) : 0 ≤ plateauCut f ∧ plateauCut f ≤ 1 :=
  ⟨measureReal_nonneg,measureReal_le_one⟩

lemma upper_before_cut (ha : Alternating f) {x : I} (hx : (x:ℝ) < upperCut f) :
    upperTrace f x < 1 :=
  lower_set_before (S := {z : I | upperTrace f z < 1})
    (fun _ _ h he => (upperTrace_mono ha h).trans_lt he) hx

lemma upper_after_cut (ha : Alternating f) {x : I} (hx : upperCut f < (x:ℝ)) :
    upperTrace f x = 1 :=
  le_antisymm (upperTrace f x).2.2 (le_of_not_gt (lower_set_after
    (S := {z : I | upperTrace f z < 1}) (fun _ _ h he => (upperTrace_mono ha h).trans_lt he) hx))

lemma noPlateau_lower (ha : Alternating f) : IsLowerSet {x : I | noPlateau f x} :=
  fun _ _ h he z hz => (threshold_mono ha (Prod.mk_le_mk.mpr ⟨h,le_rfl⟩)).trans_lt (he z hz)

lemma plateau_before_cut (ha : Alternating f) {x : I} (hx : (x:ℝ) < plateauCut f) :
    noPlateau f x := lower_set_before (noPlateau_lower ha) hx

lemma plateau_after_cut (ha : Alternating f) {x : I} (hx : plateauCut f < (x:ℝ)) :
    ∃ z : I, z < 1 ∧ threshold f (x,z) = 1 := by
  have e : ¬noPlateau f x := lower_set_after (noPlateau_lower ha) hx
  unfold noPlateau at e
  push Not at e
  obtain ⟨z,hz,h⟩ := e
  exact ⟨z,hz,le_antisymm (threshold f (x,z)).2.2 h⟩

lemma upper_le_plateau (f : Rule) : upperCut f ≤ plateauCut f :=
  measureReal_mono (fun x hx z hz => (threshold_le_upperTrace f x hz).trans_lt hx)

lemma le_upper_cut {x : I} (hx : x < 1) : inverseTrace f x ≤ upperCut f :=
  measureReal_mono (fun _ he => lt_of_le_of_lt he hx)

lemma lower_le_cut {x : I} (hx : x < 1) : lowerTrace f x ≤ lowerCut f := by
  refine le_iInf fun z => le_iInf fun hz => ?_
  exact (iInf_le_of_le z (iInf_le_of_le hz le_rfl) : lowerTrace f x ≤ threshold f (z,x)).trans
    (threshold_le_upperTrace f z hx)

lemma attained_lower_trace (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    ∃ y : I, y < 1 ∧ lowerTrace f y = lowerCut f ∧
      (∀ᵐ z : I, z < lowerTrace f y → upperTrace f z ≤ y) := by
  obtain ⟨p,h₁,h₂,hp,_⟩ := h.corner hf ha
  have m : MeasurePreserving Prod.swap (volume : Measure (I × I)) volume :=
    Measure.measurePreserving_swap
  have e := m.quasiMeasurePreserving.ae (trace_pair hf ha h)
  have s := zero_saturates hf ha h
  rw [Measure.volume_eq_prod] at e s
  have b := unitInterval.measurePreserving_symm.quasiMeasurePreserving.ae
    (Measure.ae_ae_of_ae_prod e)
  have hb : (0:I) < band := show (0:ℝ) < 0.0088 by norm_num
  obtain ⟨x,hx,hs,hb'⟩ := low_hit hb ((Measure.ae_ae_of_ae_prod s).and b)
  have hu : σ x < 1 := show 1 - (x:ℝ) < 1 from sub_lt_self _ hx.1
  refine ⟨σ x,hu,le_antisymm (lower_le_cut hu) ?_,hb'.mono fun _ he => he.1⟩
  apply le_iInf; intro z; apply le_iInf; intro hz
  obtain ⟨v,hv,he⟩ := low_hit (lt_min hb hz) hs
  obtain ⟨hv₁,hv₂⟩ := lt_min_iff.mp hv.2
  have h₀ : threshold f (x,v) = 0 := le_antisymm
    ((threshold_mono ha (show (x,v) ≤ p from
      ⟨(hx.2.trans h₁).le,(hv₁.trans h₂).le⟩)).trans_eq hp) (threshold f _).2.1
  exact ((lowerCut_le_upperTrace f hv.1).trans_eq (he h₀).symm).trans
    (threshold_mono ha (show (v,σ x) ≤ (z,σ x) from ⟨hv₂.le,le_rfl⟩))

theorem upper_cut_ge (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    (lowerCut f:ℝ) ≤ upperCut f := by
  obtain ⟨y,hy,he,hp⟩ := attained_lower_trace hf ha h
  have h₀ : Iio (lowerTrace f y) ≤ᵐ[volume] {z : I | upperTrace f z < 1} :=
    hp.mono fun _ hz h' => (hz h').trans_lt hy
  have h₁ := len_ae h₀
  rw [he,measureReal_def volume (Iio _),unitInterval.volume_Iio,
    ENNReal.toReal_ofReal (lowerCut f).2.1] at h₁
  exact h₁

#print axioms upper_cut_ge
end Colouring.Continuum
