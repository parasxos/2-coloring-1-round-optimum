module

public import TreeMatchLaw

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Insert
open ZPlateau Strip
open Hessian (W N W_true W_false)
open Collapse (Bounded bbits)
variable {f:Rule} {μ:Measure I} [IsFiniteMeasure μ] {x y z:I} {A K L D m d t:ℝ}

open Colouring.Tree (law₃ law₄)
lemma inc_int (hf:Measurable f) (μ:Measure I) [IsFiniteMeasure μ] :
    (∫ p,inc μ f p ∂μ.prod μ)=(law₃ μ).real (event f) := by
  erw [←integral_indicator_one (event_meas hf),law₃,integral_prod_symm _ (integ (bbits hf) _)]
  rfl

lemma assoc {F:T→ℝ} (hf:Bounded F) (μ:Measure I) [IsFiniteMeasure μ] :
    (∫ p,F p ∂law₃ μ)=(∫ p,∫ z,F (p.1,p.2,z) ∂μ ∂μ.prod μ) := by
  let e:= (MeasurableEquiv.prodAssoc : (Pair×I) ≃ᵐ T)
  have he: MeasurePreserving e ((μ.prod μ).prod μ) (law₃ μ):=measurePreserving_prodAssoc μ μ μ
  rw [←he.integral_comp',integral_prod _ (integ (hf.comp e.measurable) _)]
  rfl

lemma out_int (hf:Measurable f) (μ:Measure I) [IsFiniteMeasure μ] :
    (∫ p,out μ f p ∂μ.prod μ)=(law₃ μ).real (event f) := by
  erw [←integral_indicator_one (event_meas hf),assoc (bbits hf)]
  rfl

lemma lead (hf:Measurable f) (μ:Measure I) [IsFiniteMeasure μ] :
    (∫ p,inc μ f p*out μ f p ∂μ.prod μ)=(law₄ μ).real (Tree.both (event f)) := by
  have he:(Tree.both (event f)).indicator (1:Tree.Quad→ℝ)=
      fun p=>bits f (Tree.left p)*bits f p.2 := by
    funext p
    by_cases h:Tree.left p∈event f <;> by_cases h':p.2∈event f <;>
      simp [bits,Tree.both,indicator,h,h']
  rw [←integral_indicator_one (Tree.both_meas (event_meas hf)),he,law₄,integral_prod_symm _
    (integ (((bbits hf).comp Tree.left_meas).mul ((bbits hf).comp measurable_snd)) _)]
  have he' : (fun v:T=>∫ z,bits f (Tree.left (z,v))*bits f (z,v).2 ∂μ)=
      fun v=>inc μ f (v.1,v.2.1)*bits f v := by
    funext v
    rw [inc,←integral_mul_const];rfl
  rw [he',assoc (((inc_bd hf μ).comp (measurable_fst.prodMk measurable_snd.fst)).mul (bbits hf))]
  apply integral_congr_ae
  filter_upwards with p
  rw [out,←integral_const_mul];rfl

theorem upper {g:Rule} (a:Selected g) (hf:Measurable f) (μ:Measure I) [IsFiniteMeasure μ] :
    price μ f (μ.real univ) ≤ ((3+Sharp.κ₀)/8)*(μ.real univ)^4 := by
  have h:=Tree.Novel.reweighted_finite a.best (event_meas hf) μ
  have he : Tree.M (event g)-Tree.J (event g) = (3+Sharp.κ₀)/8 := by
    have hu := agreement_event a.meas
    rw [a.score] at hu
    change completedIidOptimum (volume : Measure I) = 1-2*Tree.M (event g)+2*Tree.J (event g) at hu
    unfold Sharp.κ₀
    linarith only [hu]
  change 1*(law₄ μ).real (univ ×ˢ event f)-(law₄ μ).real (Tree.both (event f))-
    (1*Tree.M (event g)-Tree.J (event g))*(law₄ μ).real univ≤0 at h
  have hu:(law₄ μ).real univ=(μ.real univ)^4:=by
    have H (X:Type) [MeasurableSpace X] (ν:Measure X) [IsFiniteMeasure ν] :
        (μ.prod ν).real univ = μ.real univ*ν.real univ:=by rw [←univ_prod_univ,measureReal_prod_prod]
    rw [law₄,law₃,H,H,H]
    ring
  have hm:(law₄ μ).real (univ ×ˢ event f)=μ.real univ*(law₃ μ).real (event f):=
    measureReal_prod_prod ..
  rw [one_mul,one_mul,he,hu,hm] at h
  unfold price cell
  simp_rw [mul_sub]
  rw [integral_sub ((integ (inc_bd hf μ) _).mul_const _)
    (integ ((inc_bd hf μ).mul (out_bd hf μ)) _),integral_mul_const,inc_int hf,lead hf,mul_comm]
  exact sub_nonpos.mp h

#print axioms upper

end Colouring.Continuum.Residual.Arms.Insert

