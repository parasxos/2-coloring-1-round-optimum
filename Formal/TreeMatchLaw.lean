module

public import TreeStepFinal

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Insert
open ZPlateau Strip
open Hessian (W N D W_true W_false)
open Collapse (Bounded bbits)
variable {f:Rule} {μ:Measure I} [IsFiniteMeasure μ] {x y z:I} {A K L m d t:ℝ}


/-! K03. Adjoin a fresh atom to a finite label law. The magnitude of
the atom may vary independently at each step. -/
def add (μ:Measure I) (z:I) (d:ℝ) := μ+d.toNNReal • Measure.dirac z

instance (μ:Measure I) [IsFiniteMeasure μ] (z:I) (d:ℝ) :
    IsFiniteMeasure (add μ z d) := by unfold add;infer_instance

lemma mass_add (μ:Measure I) [IsFiniteMeasure μ] (z:I) (hd:0≤d) :
    (add μ z d).real univ = μ.real univ+d := by
  rw [add,measureReal_add_apply,measureReal_nnreal_smul_apply,Real.coe_toNNReal _ hd,
    show (Measure.dirac z).real univ=1 from probReal_univ,mul_one]

lemma integ {X:Type} [MeasurableSpace X] {F:X→ℝ} (hf:Bounded F) (ν:Measure X) [IsFiniteMeasure ν] :
    Integrable F ν := by
  obtain ⟨c,hc⟩:=hf.bound
  exact Integrable.of_bound hf.meas.aestronglyMeasurable c
    (Eventually.of_forall fun x=>(Real.norm_eq_abs _).trans_le (hc x))

lemma row {X:Type} [MeasurableSpace X] {F:X×I→ℝ} (hf:Bounded F)
    (μ:Measure I) [IsFiniteMeasure μ] : Bounded (fun x=>∫ y,F (x,y) ∂μ) := by
  obtain ⟨c,hc⟩:=hf.bound
  refine ⟨hf.meas.stronglyMeasurable.integral_prod_right'.measurable,μ.real univ*c,?_⟩
  intro x
  rw [←Real.norm_eq_abs,←smul_eq_mul,←integral_const]
  exact (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _=>norm_nonneg _) (integrable_const _) (Eventually.of_forall
      fun y=>(Real.norm_eq_abs _).trans_le (hc (x,y))))

lemma add_int {F:I→ℝ} (hf:Bounded F) (μ:Measure I) [IsFiniteMeasure μ] (z:I) (hd:0≤d) :
    (∫ x,F x ∂add μ z d)=(∫ x,F x ∂μ)+d*F z := by
  rw [add,integral_add_measure (integ hf _) (integ hf _),integral_smul_nnreal_measure,integral_dirac]
  congr 1;change (d.toNNReal:ℝ)*_= _;rw [Real.coe_toNNReal _ hd]

lemma add_pair {F:Pair→ℝ} (hf:Bounded F) (μ:Measure I) [IsFiniteMeasure μ] (z:I) (hd:0≤d) :
    (∫ p,F p ∂(add μ z d).prod (add μ z d))=(∫ p,F p ∂μ.prod μ)+
      d*(∫ x,F (x,z) ∂μ)+d*((∫ y,F (z,y) ∂μ)+d*F (z,z)) := by
  rw [integral_prod _ (integ hf _),add_int (row hf _) μ z hd]
  have hi (x:I):Bounded (fun y=>F (x,y)):=hf.comp (measurable_const.prodMk measurable_id)
  simp_rw [add_int (hi _) μ z hd]
  rw [integral_add (integ (row hf _) _)
    ((integ (hf.comp (show Measurable (fun x:I=>(x,z)) by fun_prop)) μ).const_mul d),
    integral_const_mul,integral_prod _ (integ hf _)]

lemma ae_sum {P:I→Prop} (h:∀ᵐ x ∂μ,P x) (hz:P z) (d:ℝ) :
    ∀ᵐ x ∂add μ z d,P x := by
  rw [add,ae_add_measure_iff]
  exact ⟨h,Measure.ae_smul_measure (by rw [ae_dirac_eq];exact hz) _⟩

lemma ae_sum_pair {P:Pair→Prop} (hm:MeasurableSet {p|P p}) (h:∀ᵐ p ∂μ.prod μ,P p)
    (hx:∀ᵐ x ∂μ,P (x,z)) (hy:∀ᵐ y ∂μ,P (z,y)) (hz:P (z,z)) (d:ℝ) :
    ∀ᵐ p ∂(add μ z d).prod (add μ z d),P p := by
  rw [Measure.ae_prod_iff_ae_ae hm]
  refine ae_sum ?_ (ae_sum hy hz d) d
  filter_upwards [Measure.ae_ae_of_ae_prod h,hx] with x he hh
  exact ae_sum he hh d

def inc (μ:Measure I) (f:Rule) (p:Pair) := ∫ z,W f z p.1 p.2 ∂μ
def out (μ:Measure I) (f:Rule) (p:Pair) := ∫ z,W f p.1 p.2 z ∂μ
def cell (μ:Measure I) (f:Rule) (K:ℝ) (p:Pair) := inc μ f p*(K-out μ f p)
def price (μ:Measure I) (f:Rule) (K:ℝ) := ∫ p,cell μ f K p ∂μ.prod μ

lemma inc_bd (hf:Measurable f) (μ:Measure I) [IsFiniteMeasure μ] : Bounded (inc μ f) :=
  row ((bbits hf).comp (show Measurable (fun p:Pair×I=>(p.2,p.1)) by fun_prop)) μ
lemma out_bd (hf:Measurable f) (μ:Measure I) [IsFiniteMeasure μ] : Bounded (out μ f) :=
  row ((bbits hf).comp (show Measurable (fun p:Pair×I=>(p.1.1,p.1.2,p.2)) by fun_prop)) μ
lemma cell_bd (hf:Measurable f) (μ:Measure I) [IsFiniteMeasure μ] (K:ℝ) : Bounded (cell μ f K) :=
  (inc_bd hf μ).mul ((Bounded.const _).sub (out_bd hf μ))

lemma inc_add (hf:Measurable f) (μ:Measure I) [IsFiniteMeasure μ] (z:I) (hd:0≤d) (p:Pair) :
    inc (add μ z d) f p=inc μ f p+d*W f z p.1 p.2 :=
  add_int ((bbits hf).comp (measurable_id.prodMk measurable_const)) μ z hd
lemma out_add (hf:Measurable f) (μ:Measure I) [IsFiniteMeasure μ] (z:I) (hd:0≤d) (p:Pair) :
    out (add μ z d) f p=out μ f p+d*W f p.1 p.2 z :=
  add_int ((bbits hf).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))) μ z hd

#print axioms add_pair
#print axioms ae_sum_pair

end Colouring.Continuum.Residual.Arms.Insert

