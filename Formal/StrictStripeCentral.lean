module

public import StrictStripeCost
public import StrictChildWindow

@[expose] public section


/-! A03. Translate the central shell deficit to the unnormalized high
interval. Its missing area counts the original ones in that shell. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Stripe
open Collapse (Bounded bbits)
open Hessian Child
variable {f : Rule} {q t : I}

def coreRow (f : Rule) (q v z : I) := ∫ x in Ioc q v, W f z v x
def central (f : Rule) (q v : I) := ∫ z in Ioc q v, coreRow f q v z

lemma coreRow_bd (hf : Measurable f) (q v : I) : Bounded (coreRow f q v) := by
  let B : Table := fun p => W f p.1 v p.2
  have hb : Bounded B := (bbits hf).comp (by fun_prop)
  have he : coreRow f q v = row ((Prod.snd ⁻¹' Ioc q v).indicator B) := by
    funext z
    unfold coreRow
    rw [← integral_indicator measurableSet_Ioc]
    rfl
  rw [he]
  exact (hb.indicator (measurableSet_Ioc.preimage measurable_snd)).row

lemma coreRow_eq (hf : Measurable f) (hq : q<1) (t x : I) :
    coreRow f q (rank hq t) (rank hq x) = (1-(q:ℝ)) *
      ∫ y in Ioi t, 1-W (inward f hq) x t y := by
  have e := rank_window hq (F:=fun z => W f (rank hq x) (rank hq t) z)
    ((bits_meas hf).comp (by fun_prop)) t 1
  rw [rank_end hq,← integral_Ioc_eq_integral_Ioo,show Ioc t 1 = Ioi t from by
    ext z;exact and_iff_left z.2.2] at e
  rw [coreRow,e]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  have eh : inward f hq (x,t,y) = !f (rank hq x,rank hq t,rank hq y) := rfl
  cases h : f (rank hq x,rank hq t,rank hq y) <;> simp [W,bits,event,indicator,eh,h]

lemma central_eq (hf : Measurable f) (ha : Alternating f) (hq : q<1) (ht : t<1) :
    central f q (rank hq t) = ((rank hq t:ℝ)-q)^2 *
      (Child.slice (inward_meas hf hq) (inward_alt ha hq) t).missing (law t) := by
  have e := rank_window hq (coreRow_bd hf q (rank hq t)).meas t 1
  rw [rank_end hq,← integral_Ioc_eq_integral_Ioo,show Ioc t 1 = Ioi t from by
    ext z;exact and_iff_left z.2.2] at e
  let S := Child.slice (inward_meas hf hq) (inward_alt ha hq) t
  let F (x y : I) := 1-W (inward f hq) x t y
  have := prob ht
  have h₀ : S.missing (law t) = ((∫ x in Ioi t, ∫ y in Ioi t, F x y)/(1-(t:ℝ)))/(1-(t:ℝ)) := by
    have hu : (∫ x, ∫ y, F (max t x) (max t y) ∂law t ∂law t) = S.missing (law t) := by
      have hw (x : I) : (∫ y, F (max t x) (max t y) ∂law t) = 1-S.row (law t) x := by
        have hi : Bounded (fun y => W (inward f hq) (max t x) t (max t y)) :=
          (bbits (inward_meas hf hq)).comp (by fun_prop)
        have hi' : Integrable (fun y => W (inward f hq) (max t x) t (max t y)) (law t) :=
          Integrable.of_bound hi.meas.aestronglyMeasurable 1 (Eventually.of_forall fun _ => by
            rw [Real.norm_eq_abs,W,abs_of_nonneg (bits_bounds _ _).1];exact (bits_bounds _ _).2)
        unfold F
        rw [integral_sub (integrable_const _) hi',integral_const,probReal_univ,one_smul]
        rfl
      simp_rw [hw]
      rw [integral_sub (integrable_const _) (S.row_int (law t)),integral_const,probReal_univ,
        one_smul]
      rfl
    rw [← hu]
    simp_rw [law_integral t (F _),integral_div]
    rw [law_integral t (fun x => ∫ y in Ioi t, F x y)]
  rw [central,e]
  simp_rw [coreRow_eq hf hq,integral_const_mul]
  have h : 0 < 1-(t:ℝ) := sub_pos.mpr ht
  rw [h₀,rank_val]
  unfold F
  field_simp
  ring

#print axioms central_eq
end Colouring.Continuum.Stripe
