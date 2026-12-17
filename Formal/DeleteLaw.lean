module

public import DeleteCount

@[expose] public section


/-! No change of the joint seed law is needed in this comparison. -/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Removal
open Colouring.Tree

variable {f : Rule} {s : I} {τ : ℝ}

theorem pair_deletion (hf : Measurable f) (hb : Best τ (event f)) (hp : no_peak f s) :
    let g := event f
    let r := retained g s
    τ * M g - J g =
      τ * M r - J r + (s:ℝ)*(3*τ*M g-4*J g) -
      (∫ p in block s, Removal.payoff f τ p) + P₂ f s := by
  let g := event f
  have hg := event_meas hf
  have hr : MeasurableSet (retained g s) :=
    hg.inter (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))
  have hs : MeasurableSet (separated f s) :=
    (both_meas hg).inter (measurableSet_Iic.prod
      (measurableSet_Ioi.prod (measurableSet_Ioi.prod measurableSet_Iic)))
  have ht := bmf s hf
  have hu := bjf s hf
  have hi : Integrable (fun x : Q => mf s f (x 1,x 2,x 3)) volume :=
    tail_pres.integrable_comp_of_integrable ht.int
  have hj : Integrable (fun x : Q => jf s f (order4 x)) volume :=
    order4_pres.integrable_comp_of_integrable hu.int
  have hk : Integrable (quadField (separated f s)) volume :=
    order4_pres.integrable_comp_of_integrable ((integrable_const (1:ℝ)).indicator hs)
  have he : (∫ x : Q, mf s f (x 1,x 2,x 3)) = ∫ y, mf s f y :=
    (integral_map tail_pres.aemeasurable ht.meas.aestronglyMeasurable).symm.trans
      (by rw [tail_pres.map_eq])
  have hd : (∫ x : Q, jf s f (order4 x)) = ∫ z, jf s f z :=
    (integral_map order4_pres.aemeasurable hu.meas.aestronglyMeasurable).symm.trans
      (by rw [order4_pres.map_eq])
  have hm := integral_congr_ae ((count hp).mono (fun _ h => h.1))
  have hq := integral_congr_ae ((count hp).mono (fun _ h => h.2))
  have hi₀ := meanCost_int hg (measurableSet_Iic (a:=s))
  have hj₀ := jointCost_int hg (measurableSet_Iic (a:=s))
  erw [mean_val hr,integral_add ((mean_int hg).sub hi₀) hi,
    integral_sub (mean_int hg) hi₀,mean_val hg,he] at hm
  erw [joint_val hr,integral_add (((joint_int hg).sub hj₀).add hj) hk,
    integral_add ((joint_int hg).sub hj₀) hj,integral_sub (joint_int hg) hj₀,joint_val hg,hd,
    show (∫ x, quadField (separated f s) x) = P₂ f s from quad_val hs] at hq
  have h := first_order hg (measurableSet_Iic (a:=s)) hb
  rw [int_len] at h
  dsimp only [g] at hm hq ⊢
  rw [hm,hq,payoff_sum hf]
  linarith only [h]

end Colouring.Continuum.Removal
#print axioms Colouring.Continuum.Removal.pair_deletion
