module

public import TreeOrdered
public import SharpMarked

@[expose] public section


/-! A09. Exact simultaneous replacement at a measurable family of
ordered pairs. The end-pair interaction is zero as soon as the
outgoing action is unchanged on the next possible starting label. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.PairStep

variable {f u v : Rule} {Y Z : Set I}

lemma patch_exact (hd : Disjoint Y Z)
    (hz : ∀ᵐ p:T, p.1 ∈ Y → p.2.1 ∈ Z → p.2.2 ∈ Y → v p = f p) :
    ∀ᵐ x : Q, interaction f (patch (Y ×ˢ Z) f u v) x =
      ((Y ×ˢ Z) ×ˢ (univ : Set P)).indicator (shared f u v) (middle x) := by
  classical
  have mp : MeasurePreserving (fun x : Q => (x 0,x 1,x 2)) volume volume :=
    (show MeasurePreserving Tree.left volume volume from left_projection).comp Tree.order4_pres
  have hi : Separate (Y ×ˢ Z) :=
    fun _ _ _ h h' => disjoint_left.mp hd h'.1 h.2
  filter_upwards [mp.quasiMeasurePreserving.ae hz] with x hx
  by_cases h : (x 1,x 2) ∈ Y ×ˢ Z
  · have hn := hi _ _ (x 3) h
    have hl : (x 0,x 1) ∉ Y ×ˢ Z := fun e => hi _ _ _ e h
    rw [indicator_of_mem (show middle x ∈ (Y ×ˢ Z) ×ˢ univ from ⟨h,mem_univ _⟩)]
    simp only [interaction,diff,patch,middle,shared,ite_eq_left h,ite_eq_right hn]
  rw [indicator_of_notMem (show middle x ∉ (Y ×ˢ Z) ×ˢ univ from fun e => h e.1)]
  by_cases hl : (x 0,x 1) ∈ Y ×ˢ Z
  · by_cases hr : (x 2,x 3) ∈ Y ×ˢ Z
    · simp only [interaction,diff,patch,ite_eq_right h,ite_eq_left hl,ite_eq_left hr,
        hx hl.1 hl.2 hr.1,sub_self,zero_mul]
    simp only [interaction,diff,patch,ite_eq_right h,ite_eq_left hl,ite_eq_right hr,
      sub_self,mul_zero]
  simp only [interaction,diff,patch,ite_eq_right h,ite_eq_right hl,sub_self,zero_mul]

theorem patch_value (t : ℝ) (hf : Measurable f) (hu : Measurable u) (hv : Measurable v)
    (hy : MeasurableSet Y) (hz : MeasurableSet Z) (hd : Disjoint Y Z)
    (he : ∀ᵐ p:T, p.1 ∈ Y → p.2.1 ∈ Z → p.2.2 ∈ Y → v p = f p) :
    tilt t (point f) - tilt t (point (patch (Y ×ˢ Z) f u v)) =
      2 * ∫ p in Y ×ˢ Z, gain t f u v p := by
  let S := Y ×ˢ Z
  have hi : Separate S := fun _ _ _ h h' => disjoint_left.mp hd h'.1 h.2
  have hs := hy.prod hz
  have hg := patch_meas hs hf hu hv
  let H := (S ×ˢ (univ : Set P)).indicator (shared f u v)
  have heH : (∫ x, H (middle x)) =
      ∫ p in S, row inward (diff f u) p * row outward (diff f v) p := by
    have hm : Measurable H := (shared_meas hf hu hv).indicator (hs.prod MeasurableSet.univ)
    rw [← integral_map middle_mp.aemeasurable hm.aestronglyMeasurable,middle_mp.map_eq]
    exact shared_eq hf hu hv hs
  have iu := (variation t hf hu).1
  have iv := (variation t hf hv).1
  rw [(variation t hf hg).2,integral_congr_ae (patch_exact (u:=u) hd he),heH,
    patch_linear t hi,integral_add (gate_int inward hs iu) (gate_int outward hs iv),
    gate_eq inward_mp hs iu,gate_eq outward_mp hs iv]
  unfold gain
  erw [integral_sub ((row_int inward_mp iu).add (row_int outward_mp iv)).integrableOn
    (shared_int hf hu hv).integrableOn,
    integral_add (row_int inward_mp iu).integrableOn (row_int outward_mp iv).integrableOn]

theorem patch_optimal {t : ℝ} (hf : Measurable f) (ho : Optimal t f)
    (hu : Measurable u) (hv : Measurable v)
    (hy : MeasurableSet Y) (hz : MeasurableSet Z) (hd : Disjoint Y Z)
    (he : ∀ᵐ p:T, p.1 ∈ Y → p.2.1 ∈ Z → p.2.2 ∈ Y → v p = f p)
    (h : ∀ᵐ p:P, p.1 ∈ Y → p.2 ∈ Z → 0 ≤ gain t f u v p) :
    Optimal t (patch (Y ×ˢ Z) f u v) := by
  have hh : 0 ≤ ∫ p in Y ×ˢ Z, gain t f u v p :=
    setIntegral_nonneg_ae (hy.prod hz) (h.mono fun _ hp e => hp e.1 e.2)
  exact fun g hg => le_trans (sub_nonneg.mp
    ((mul_nonneg (by norm_num : (0:ℝ)≤2) hh).trans_eq
      (patch_value t hf hu hv hy hz hd he).symm)) (ho g hg)

#print axioms patch_optimal
end Colouring.Continuum.PairStep
