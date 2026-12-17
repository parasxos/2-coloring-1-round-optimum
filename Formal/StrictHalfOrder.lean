module

public import StrictHalf

@[expose] public section

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Half

variable {s : I} {u : I → ℝ} {τ : ℝ}

def moment (b u : I → ℝ) := ∫ i, b i*u i

lemma bound (hu : Measurable u) (hb : ∀ i, |u i| ≤ 1) {b : I → ℝ}
    (hi : Integrable b volume) : Integrable (fun i => b i*u i) volume :=
  hi.mul_bdd hu.aestronglyMeasurable (c:=1)
    (Eventually.of_forall fun i => by rw [Real.norm_eq_abs]; exact hb i)

theorem one_lt (hs : 0 < s) (hu : Measurable u) (hb : ∀ i, |u i| ≤ 1)
    (hc : ∃ c < τ, ∀ i ∈ Ioo (0:I) s, u i ≤ c) :
    moment (one s) u < τ*(s:ℝ) := by
  obtain ⟨c,hc,he⟩ := hc
  have q : moment (one s) u ≤ ∫ i, one s i*c := by
    apply integral_mono (bound hu hb (one_int s)) ((one_int s).mul_const _)
    intro i
    by_cases h : i ∈ Ioo (0:I) s
    · simpa [one,h] using he i h
    · simp [one,h]
  rw [integral_mul_const,one_mass,mul_comm] at q
  exact q.trans_lt (mul_lt_mul_of_pos_right hc hs)

private lemma hit {x y : I} (h : x < y) {P : I → Prop} (hp : ∀ᵐ i, P i) :
    ∃ i ∈ Ioo x y, P i := by
  have e : volume (Ioo x y) ≠ 0 := by
    rw [unitInterval.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne'
  exact Measure.exists_mem_of_measure_ne_zero_of_ae e (ae_restrict_of_ae hp)

lemma split_order (hs : 0 < s) (hu : Measurable u) (hb : ∀ i, |u i| ≤ 1)
    (hm : MonotoneOn u (Ioo (0:I) s)) :
    0 ≤ moment (split s) u ∧
    (moment (split s) u = 0 → ∀ i ∈ Ioo (0:I) s, u i = u (mid s)) := by
  let w := fun i => split s i*u i - split s i*u (mid s)
  have hi : Integrable w volume :=
    (bound hu hb (split_int s)).sub ((split_int s).mul_const _)
  have hp : 0 ≤ w := by
    intro i
    change 0 ≤ split s i*u i - split s i*u (mid s)
    by_cases h : i ∈ Ioo (0:I) s
    · rcases lt_trichotomy i (mid s) with e|e|e
      · have d : split s i = -1 := by simp [split,h.1,e,e.not_gt]
        rw [d]
        linarith only [hm h (interior hs) e.le]
      · simp [e]
      · have d : split s i = 1 := by simp [split,h.2,e,e.not_gt]
        rw [d]
        linarith only [hm (interior hs) h e.le]
    · simp [split_vanish s i h]
  have e : (∫ i, w i) = moment (split s) u := by
    unfold w moment
    rw [integral_sub (bound hu hb (split_int s)) ((split_int s).mul_const _),
      integral_mul_const,split_mass hs,zero_mul,sub_zero]
  refine ⟨(integral_nonneg hp).trans_eq e,?_⟩
  intro hz
  have q := (integral_eq_zero_iff_of_nonneg hp hi).mp (e.trans hz)
  have a : ∀ᵐ i, i ∈ Ioo (0:I) s → u i = u (mid s) := by
    filter_upwards [q] with i hi
    intro h
    change split s i*u i - split s i*u (mid s) = 0 at hi
    rcases lt_trichotomy i (mid s) with e|e|e
    · have d : split s i = -1 := by simp [split,h.1,e,e.not_gt]
      rw [d] at hi
      linarith only [hi]
    · rw [e]
    · have d : split s i = 1 := by simp [split,h.2,e,e.not_gt]
      rw [d] at hi
      linarith only [hi]
  intro i h
  obtain ⟨l,hl,el⟩ := hit h.1 a
  obtain ⟨r,hr,er⟩ := hit h.2 a
  have h₁ : l ∈ Ioo (0:I) s := ⟨hl.1,hl.2.trans h.2⟩
  have h₂ : r ∈ Ioo (0:I) s := ⟨h.1.trans hr.1,hr.2⟩
  exact le_antisymm ((hm h h₂ hr.1.le).trans_eq (er h₂))
    ((el h₁).symm.trans_le (hm h₁ h hl.2.le))

#print axioms split_order
end Colouring.Continuum.Half
