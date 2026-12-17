module

public import RemovalPairs
public import SharpAssembly

@[expose] public section


/-! Deleting the initial class leaves an admissible unnormalized rule.
The calculation only uses the two low-pair formulas and the null products. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Removal
open Colouring.Tree

lemma int_len (s : I) : volume.real (Iic s) = (s:ℝ) := by
  rw [measureReal_def,unitInterval.volume_Iic,ENNReal.toReal_ofReal s.2.1]

lemma tail_len (s : I) : volume.real (Ioi s) = 1 - (s:ℝ) := by
  rw [measureReal_def,unitInterval.volume_Ioi,ENNReal.toReal_ofReal (sub_nonneg.mpr s.2.2)]

theorem deletion {τ : ℝ} {f : Rule} {s : I} (a : Onset τ f) (hs : (s:ℝ) = 1-τ)
    (hL : Flat f s) (hR : Flat (flipOuter f) s) :
    Sharp.Deletion (lowerCut f) (lowerCut (flipOuter f)) (1-τ) := by
  let g := event f
  let q := lowerCut f
  let t := lowerCut (flipOuter f)
  have hg := event_meas a.meas
  have hr : MeasurableSet (retained g s) :=
    hg.inter (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))
  have hl : MeasurableSet (lpair s q) :=
    measurableSet_Iic.prod (measurableSet_Iic.prod measurableSet_Ioi)
  have ht : MeasurableSet (rpair s t) :=
    measurableSet_Ioi.prod (measurableSet_Iic.prod measurableSet_Iic)
  have hm : MeasurableSet (midpair s q t) :=
    measurableSet_Ioi.prod (measurableSet_Iic.prod (measurableSet_Iic.prod measurableSet_Ioi))
  have hj : Integrable (quadField (midpair s q t)) volume :=
    order4_pres.integrable_comp_of_integrable ((integrable_const (1:ℝ)).indicator hm)
  have h₁ : Integrable (fun x => meanField g x - meanCost (Iic s) g x) volume := (mean_int hg).sub (meanCost_int hg (measurableSet_Iic (a:=s)))
  have h₂ : Integrable (fun x => jointField g x - jointCost (Iic s) g x) volume := (joint_int hg).sub (jointCost_int hg (measurableSet_Iic (a:=s)))
  have h₃ : Integrable (fun x => meanField g x - meanCost (Iic s) g x +
      meanField (lpair s q) x) volume := h₁.add (mean_int hl)
  have e := formulas a hs hL hR
  have em := integral_congr_ae (e.mono (fun _ h => h.1))
  have ej := integral_congr_ae (e.mono (fun _ h => h.2))
  rw [mean_val hr,integral_add h₃ (mean_int ht),
    integral_add h₁ (mean_int hl),integral_sub (mean_int hg) (meanCost_int hg measurableSet_Iic),
    mean_val hg,mean_val hl,mean_val ht] at em
  rw [joint_val hr,integral_add h₂ hj,integral_sub (joint_int hg) (jointCost_int hg measurableSet_Iic),
    joint_val hg,show (∫ x, quadField (midpair s q t) x) = _ from quad_val hm] at ej
  have hf := first_order hg (show MeasurableSet (Iic s) from measurableSet_Iic) a.best
  rw [(a.contact.moments a.pos).2.2,int_len,hs] at hf
  have lp : M (lpair s q) = (1-τ)*((1-τ)*(1-(q:ℝ))) := by
    rw [M,lpair,vprod,vprod,int_len,tail_len,hs]
  have rp : M (rpair s t) = (1-(t:ℝ))*((1-τ)*(1-τ)) := by
    rw [M,rpair,vprod,vprod,int_len,tail_len,hs]
  rw [lp,rp] at em
  rw [midpair,vprod,vprod,vprod,int_len,tail_len,tail_len,hs] at ej
  refine ⟨s,retained g s,hs,hr,inter_subset_right,?_⟩
  rw [em,ej]
  dsimp only [g,q,t] at *
  linarith only [hf,a.contact.1]

end Colouring.Continuum.Removal
#print axioms Colouring.Continuum.Removal.deletion
