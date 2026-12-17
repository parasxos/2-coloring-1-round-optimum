module

public import ActiveTriangle

@[expose] public section


open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Intermediate
open Colouring.Tree Removal ZPlateau
open Collapse (n Y bn byOut bbits)
variable {f : Rule} {r : I}

lemma active_height (hf : Measurable f) (ha : Alternating f) (c : I) (p : I × I) :
    H₀ f c p ≤ max ((c:ℝ)-(1-n f p)) 0 := by
  let S := {z | f (z,p) = true}
  have hm : MeasurableSet S := (event_meas hf).preimage (measurable_id.prodMk measurable_const)
  have he : H₀ f c p = volume.real (Iic c ∩ S) := by
    change (∫ z in Iic c, S.indicator (1:I → ℝ) z) = _
    erw [setIntegral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]
  erw [he,← show volume.real (Icc (σ (inDeg f p)) c) = _ from unit_len _ _]
  refine measureReal_mono ?_
  intro z hz
  refine ⟨?_,hz.1⟩
  have hn : 1-(z:ℝ) ≤ n f p :=
    Collapse.mono_length fun x hx => Bool.le_iff_imp.mp (ha hx.le le_rfl le_rfl) hz.2
  change 1-n f p ≤ (z:ℝ)
  linarith

lemma price_paid (h : Selected f) (r : I) :
    ∀ᵐ p : I × I, (min (Y f p) (r:ℝ))^2/2 - missing f r p.2 ≤ (1-n f p)*Y f p := by
  have ho : Optimal (2-2*(1:ℝ)) f := by
    norm_num
    exact fun g hg => h.min.1 g hg.nullMeasurable
  filter_upwards [incoming_of_ordered h.meas ho] with p hp
  have hl := (bbits h.meas).comp (measurable_id.prodMk (measurable_const (a:=p)))
  have hr := (bn h.meas).comp (measurable_id.prodMk (measurable_const (a:=p.1)))
  have he : (∫ z, n f (z,p.1)) - (∫ z, bits f (z,p)*n f (z,p.1)) ≤ 1 - n f p := by
    rw [← Collapse.int_in h.meas p]
    have hi : (∫ z, n f (z,p.1)-bits f (z,p)*n f (z,p.1)) ≤ ∫ z, 1-bits f (z,p) := by
      refine integral_mono (hr.sub (hl.mul hr)).int ((Collapse.Bounded.const 1).sub hl).int ?_
      intro z
      have hl' := (bits_bounds f (z,p)).2
      have hr' : n f (z,p.1) ≤ 1 := measureReal_le_one
      dsimp only [id_eq]
      linarith only [mul_nonneg (sub_nonneg.mpr hl') (sub_nonneg.mpr hr')]
    erw [integral_sub hr.int (hl.mul hr).int,integral_sub (integrable_const _) hl.int,
      integral_const,probReal_univ,one_smul] at hi
    exact hi
  apply (price_triangle h.meas h.alt p r).trans
  unfold IncomingTest at hp
  dsimp only at hp
  unfold Collapse.n Collapse.Y at *
  linarith only [he,hp]

private lemma cover_height {V r m η T P : ℝ} (ht : 0 < T) (hr : 0 ≤ r)
    (hr' : r ≤ T) (hp : T ≤ P) (hv : V ≤ P) (hn : 0 ≤ η) (hm : 0 ≤ m)
    (he : min V r ^ 2/2-m ≤ η*V) :
    V-η ≤ P-r^2/(2*P)+m/T := by
  have hP := ht.trans_le hp
  have hc : r^2-(min V r)^2 ≤ 2*P*(P-V) := by
    rcases le_total V r with h|h
    · rw [min_eq_left h]
      linarith only [sq_nonneg (P-V),pow_le_pow_left₀ hr (hr'.trans hp) 2]
    rw [min_eq_right h,sub_self]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hv)
  have hb : V-η ≤ P-r^2/(2*P)+m/P := by
    field_simp
    linarith only [hc,he,mul_le_mul_of_nonneg_left hv hn]
  exact hb.trans (add_le_add le_rfl (div_le_div_of_nonneg_left hm ht hp))

lemma price_point {B T U H V r m η : ℝ} (ht : 0 < T) (hu : 0 < U)
    (hb : 0 ≤ B) (hr : 0 ≤ r) (hr' : r ≤ T) (hm : 0 ≤ m)
    (hn : 0 ≤ η) (ha : H ≤ max (T-η) 0) (hy : V-T ≤ U)
    (hc : H*max (V-T) 0 ≤ B) (he : min V r ^ 2/2-m ≤ η*V) :
    H+V-2*T ≤ B/U + max (U-T) (-(r^2)/(2*(T+B/U))) + m/T := by
  have hm' := div_nonneg hm ht.le
  rcases le_total H U with h|h
  · linarith only [capped hu h hy hc,
      le_max_left (U-T) (-(r^2)/(2*(T+B/U))),hm']
  have hl : H ≤ T-η := (le_max_iff.mp ha).resolve_right (not_le_of_gt (hu.trans_le h))
  have hv : V ≤ T+B/U := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hu,mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hu.le).trans
      ((mul_le_mul_of_nonneg_right h (le_max_right _ _)).trans hc)
  have hp := cover_height ht hr hr' (le_add_of_nonneg_right (div_nonneg hb hu.le)) hv hn hm he
  rw [neg_div]
  linarith only [hp,hl,le_max_right (U-T) (-(r^2/(2*(T+B/U))))]

end Colouring.Continuum.Intermediate
#print axioms Colouring.Continuum.Intermediate.price_point
