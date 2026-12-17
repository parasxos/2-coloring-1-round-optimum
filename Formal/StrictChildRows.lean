module

public import StrictChildCauchy

@[expose] public section


/-!
E05. An identically missing row creates a quadratic local loss. In
particular, the absent mass at the extreme rank bounds the gain from
adding a new incoming position. The whole shell deficit may be used
here, independently of its use in the weighted triangle bound.
-/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Child

variable {f : Rule} {t r : I} {τ : ℝ}

def omitted (f : Rule) (t : I) := {x : I | t < x ∧ f (x,t,1) ≠ true}

lemma omitted_meas (hf : Measurable f) (t : I) : MeasurableSet (omitted f t) :=
  measurableSet_Ioi.inter ((event_meas hf).preimage
    (measurable_id.prodMk measurable_const)).compl

lemma omitted_local (hf : Measurable f) (ha : Alternating f)
    (ht : t < 1) (hp : 0 < τ) (hz : 9/8*τ ≤ 1-(t:ℝ)) :
    τ*(volume.real (omitted f t))^2 ≤ raw f τ t := by
  have := prob ht
  have hd := omitted_meas hf t
  have h (x : I) (hx : x ∈ omitted f t) (y : I) : bits f (max t x,t,y) = 0 := by
    rw [max_eq_right hx.1.le]
    exact indicator_of_notMem (show (x,t,y) ∉ event f from fun e =>
      hx.2 (Bool.le_iff_imp.mp (ha le_rfl le_rfl y.2.2) e)) _
  have h₁ (x : I) (hx : x ∈ omitted f t) : (slice hf ha t).row (law t) x = 0 :=
    integral_eq_zero_of_ae (Eventually.of_forall fun _ => h x hx _)
  have he := (slice hf ha t).empty_rows (law t) hd ((le_div_iff₀ hp).mpr hz) h₁
    (fun x hx => h x hx _)
  rw [law_mass hd (t:=t) (fun _ hx => hx.1)] at he
  rw [scale_eq hf ha ht hp]
  apply le_trans _ (mul_le_mul_of_nonneg_left he (mul_nonneg hp.le (sq_nonneg _)))
  have hs : 0 < 1-(t:ℝ) := sub_pos.mpr ht
  exact le_of_eq (by field_simp)

theorem omitted_bound (hf : Measurable f) (ha : Alternating f)
    (hr : r < 1) (hp : 0 < τ) (hz : 9/8*τ ≤ 1-(r:ℝ)) :
    (∫ t in Iic r, volume.real (omitted f t)) ≤ Real.sqrt ((r:ℝ)*loss f τ/τ) := by
  simpa only [one_mul,zero_mul,add_zero] using charge_sum (w:=fun t => volume.real (omitted f t))
    hf hp hr (A:=1) (B:=0) zero_le_one le_rfl hp (fun t ht =>
      ⟨_,omitted_local hf ha (ht.trans_lt hr) hp
        (hz.trans (sub_le_sub_left (show (t:ℝ) ≤ r from ht) 1)),by simp⟩)

def benefit (f : Rule) (τ : ℝ) (t : I) := max (1-τ-volume.real {x | f (x,t,1) ≠ true}) 0

lemma point_charge (f : Rule) (τ : ℝ) (t : I) :
    1-τ-(t:ℝ) ≤ benefit f τ t + volume.real (omitted f t) := by
  let E := {x | f (x,t,1) ≠ true}
  have sub : E ⊆ Iic t ∪ omitted f t := fun x hx =>
    (le_or_gt x t).imp_right (fun k => ⟨k,hx⟩)
  have h := (measureReal_mono (μ:=volume) sub).trans (measureReal_union_le _ _)
  rw [measureReal_def volume (Iic _),unitInterval.volume_Iic,ENNReal.toReal_ofReal t.2.1] at h
  have he : 1-τ-volume.real E ≤ benefit f τ t := le_max_left _ _
  linarith only [h,he]

lemma first_moment (r : I) : (∫ t in Iic r, (t:ℝ)) = (r:ℝ)^2/2 := by
  have hs : Icc (0:ℝ) 1 ∩ Iic (r:ℝ) = Icc 0 (r:ℝ) := by
    ext x
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans r.2.2⟩,h.2⟩⟩
  rw [← integral_indicator measurableSet_Iic]
  change (∫ t : I, (Iic (r:ℝ)).indicator (fun x => x) t) = _
  rw [integral_subtype measurableSet_Icc,setIntegral_indicator measurableSet_Iic,hs,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le r.2.1,integral_id]
  ring

lemma missing_int {D : Set (I × I)} (hd : MeasurableSet D) :
    Integrable (fun t => volume.real {x | (t,x) ∈ D}) volume := by
  have hm : Measurable (fun t => volume.real {x | (t,x) ∈ D}) := by
    have e (t : I) : volume.real {x | (t,x) ∈ D} = ∫ x, D.indicator (1:I × I → ℝ) (t,x) :=
      (integral_indicator_one (show MeasurableSet {x | (t,x) ∈ D} from
        hd.preimage (measurable_const.prodMk measurable_id))).symm
    simp_rw [e]
    exact (show Measurable (D.indicator (1:I × I → ℝ)) from measurable_const.indicator hd
      ).stronglyMeasurable.integral_prod_right'.measurable
  exact Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun _ => by
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)

theorem benefit_bound (hf : Measurable f) (ha : Alternating f)
    (hr : r < 1) (hp : 0 < τ) (hz : 9/8*τ ≤ 1-(r:ℝ)) :
    (r:ℝ)*(1-τ)-(r:ℝ)^2/2-Real.sqrt ((r:ℝ)*loss f τ/τ) ≤ ∫ t, benefit f τ t := by
  have hd : MeasurableSet {p : I × I | f (p.2,p.1,1) ≠ true} :=
    ((event_meas hf).preimage (measurable_snd.prodMk
      (measurable_fst.prodMk measurable_const))).compl
  have hi : Integrable (fun t => volume.real (omitted f t)) volume :=
    missing_int ((measurableSet_lt measurable_fst measurable_snd).inter hd)
  have hb : Integrable (benefit f τ) volume :=
    ((integrable_const _).sub (missing_int hd)).sup (integrable_const 0)
  have it : Integrable (fun t : I => (t:ℝ)) volume := Integrable.of_bound
    measurable_subtype_coe.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg x.2.1]; exact x.2.2)
  have ht := integral_mono (((integrable_const (1-τ)).sub it).integrableOn (s:=Iic r))
    (hb.add hi).integrableOn (point_charge f τ)
  erw [integral_sub (integrable_const _) it.integrableOn,first_moment,setIntegral_const,
    smul_eq_mul,measureReal_def,unitInterval.volume_Iic,ENNReal.toReal_ofReal r.2.1,
    integral_add hb.integrableOn hi.integrableOn] at ht
  exact le_trans (by linarith only [omitted_bound hf ha hr hp hz,ht])
    (setIntegral_le_integral (s:=Iic r) hb (Eventually.of_forall fun _ => le_max_right _ _))

#print axioms omitted_bound
#print axioms benefit_bound
end Colouring.Continuum.Child
