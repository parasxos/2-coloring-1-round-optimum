module

public import StrictLiftLow

@[expose] public section


/-! W11–W18. The one-rank errors tend to zero on every sequence approaching the top. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Lift
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)

open WeightedLayer (selected Pinned pairValue)
open Hessian (W W_false W_true)
def face (f:Rule) (x:I):ℝ := ∫ z,N f z x
def middle (f:Rule) (x:I):ℝ := ∫ z,D f z x
def full (f:Rule) := volume.real (selected f)
def tolerance (f:Rule) (x:I) := 1-full f-face f x

lemma middle_eq (hf:Measurable f) (x:I) : (∫ z,N f x z)=middle f x := by
  have he:Bounded (fun v:Pair=>bits f (v.1,x,v.2)) := (Collapse.bbits hf).comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hh:=(integral_prod _ he.int).symm.trans (integral_prod_symm _ he.int)
  simp only [Collapse.int_in hf,Collapse.int_out hf (_,x)] at hh
  exact hh.symm

lemma middle_flip (hf:Measurable f) (x:I) : middle (flipOuter f) x=middle f x :=
  middle_eq hf x

lemma m₁ (f:Rule) (x:I) :
    Hessian.m₁ f x=face (flipOuter f) x+face f x+middle f x:=rfl

lemma face_integral (hf:Measurable f) (x:I) :
    (∫ p:Pair,W f p.1 p.2 x)=face f x := by
  have he:Bounded (fun p:Pair=>W f p.1 p.2 x) := (Collapse.bbits hf).comp
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  erw [Measure.volume_eq_prod (α:=I) (β:=I),integral_prod_symm _ he.int]
  simp only [W,Collapse.int_in hf];rfl

lemma face_other (hf:Measurable f) (x:I) :
    (∫ p:Pair,W f x p.1 p.2)=face (flipOuter f) x := by
  have he:Bounded (fun p:Pair=>W f x p.1 p.2) := (Collapse.bbits hf).comp
    (measurable_const.prodMk measurable_id)
  erw [Measure.volume_eq_prod (α:=I) (β:=I),integral_prod _ he.int]
  simp only [W,Collapse.int_out hf (x,_)];rfl

lemma full_eq (d:State f r) :
    full f=q f*(1-q f)-WeightedLayer.total f := by
  rw [WeightedLayer.selected_total d.meas d.alt d.sign d.pos,sub_sub_cancel]
  rfl

variable (d:State f r) (ho:∀ᵐ x:I,lowerCut f<x → upperTrace f x=1)
    (hn:∀ᵐ p:Pair,threshold f p≠1)

include d ho
lemma face_limit {w:ℕ→I} (hw:∀ n,w n<1) (ht:Tendsto w atTop (𝓝 1)) :
    Tendsto (fun n=>face f (w n)) atTop (𝓝 (1-full f)) := by
  have hh : (∫ y,inverseTrace f y)=full f := by
    have he:=WeightedLayer.null_axis d.alt ho 0
    simp only [show ((0:I):ℝ)=0 from rfl,sub_zero,WeightedLayer.endpoint] at he
    rw [WeightedLayer.split_cut (inverse_integrable f) (lowerCut f),
      setIntegral_congr_ae (f:=inverseTrace f) (measurableSet_Iio (a:=lowerCut f)) (g:=fun _ => (0:ℝ))
        (Eventually.of_forall fun _ h=>inverse_zero h),
      integral_zero,zero_add,he,full_eq d]
  have hu : (∫ y,1-inverseTrace f y)=1-full f := by
    rw [integral_sub (integrable_const _) (inverse_integrable _),integral_const,
      probReal_univ,one_smul,hh]
  rw [←hu]
  refine tendsto_integral_of_dominated_convergence (fun _=>1)
    (fun n=>((Hessian.N_bd d.meas).comp
      (measurable_id.prodMk measurable_const)).meas.aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro n
    filter_upwards with y
    erw [Real.norm_eq_abs,abs_of_nonneg (inDeg f (y,w n)).2.1]
    exact (inDeg f (y,w n)).2.2
  filter_upwards [in_high_limit d.meas d.alt] with y hy
  exact hy w hw ht

omit ho in
include hn in
lemma middle_limit {w:ℕ→I} (hw:∀ n,w n<1) (ht:Tendsto w atTop (𝓝 1)) :
    Tendsto (fun n=>middle f (w n)) atTop (𝓝 0) := by
  rw [←integral_zero (μ:=(volume:Measure I)) (G:=ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun _=>1)
    (fun n=>((Hessian.D_bd d.meas).comp
      (measurable_id.prodMk measurable_const)).meas.aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro n
    filter_upwards with y
    erw [Real.norm_eq_abs,abs_of_nonneg (outDeg f (y,w n)).2.1]
    exact (outDeg f (y,w n)).2.2
  filter_upwards [ae_fwd hn] with y hy
  exact TopAxis.lim_n d.flip.meas d.flip.alt hw ht (j:=y) hy

#print axioms face_limit
#print axioms middle_limit

end Colouring.Continuum.Residual.Arms.Lift
