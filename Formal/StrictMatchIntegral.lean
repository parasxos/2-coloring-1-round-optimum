module

public import StrictMatchLocal

@[expose] public section


/-! K05. Integrate both parts of the residual cube, retaining the preceding band debit. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y z ξ : I} {p : Blocks}

variable (a:Source g r) (hl:cEdge g r < σ l)
include a hl
lemma core_le : lowerCut g ≤ σ l := ((a.qedge).trans hl).le

lemma missing_bound : dM g l ≤ α g l * β g l := by
  have hg := a.pins.state.meas
  have hh : (∫ y in J g l, M g l y) ≤ ∫ y in J g l, unpaid g l y * β g l := by
    refine setIntegral_mono_on (M_bd hg l).int.integrableOn
      ((unpaid_bd hg l).int.mul_const _).integrableOn measurableSet_Ioo ?_
    intro y hy
    by_cases h : y∈F g l
    · rw [unpaid,indicator_of_mem h,Pi.one_apply,sub_self,zero_mul]
      exact (sub_eq_zero.mpr h.2.symm).le
    rw [unpaid,indicator_of_notMem h,sub_zero,one_mul]
    exact M_le a hy
  rw [integral_mul_const,unpaid_mass hg (core_le a hl)] at hh
  exact hh

lemma band_sum :
    (∫ ξ in Strip.band g, bill g r l ξ) ≤ gap g * priceBase g r l +
      gap g*(∫ y in J g l, dA g l y) := by
  have hg := a.pins.state.meas
  have he : (∫ ξ in Strip.band g, bill g r l ξ) ≤
      ∫ ξ in Strip.band g, priceBase g r l + gap g*nA g l ξ :=
    setIntegral_mono_on_ae (bill_bd r hg l).int.integrableOn
      ((integrable_const _).add ((nA_bd hg l).int.const_mul _).integrableOn)
      measurableSet_Ioo (band_bound a hl)
  rw [integral_add (integrable_const _) ((nA_bd hg l).int.const_mul _).integrableOn,
    setIntegral_const,smul_eq_mul,a.mass,integral_const_mul,dA_mass a hl] at he
  exact he

lemma main_sum {Y R : ℝ} (hy : ∀ y, y∈J g l → remPrice g r l y ≤ Y*M g l y + R) :
    (∫ y in J g l, bill g r l y) + gap g*(∫ y in J g l, dA g l y) ≤
      Strip.L g l*(priceBase g r l-riseH g r l*gap g+R)+riseH g r l*WeightedLayer.total g+
      firstFil g r l*dM g l+(Y-coreK g r)*dM g l := by
  have hg := a.pins.state.meas
  let c := priceBase g r l-riseH g r l*gap g+R
  let I₀ := volume.restrict (J g l)
  have he : Integrable (fun y => riseH g r l*exc g y) I₀ :=
    ((exc_int g).const_mul _).integrableOn
  have hn : Integrable (fun y => firstFil g r l*nA g l y) I₀ :=
    ((nA_bd hg l).int.const_mul _).integrableOn
  have hm : Integrable (fun y => (Y-coreK g r)*M g l y) I₀ :=
    ((M_bd hg l).int.const_mul _).integrableOn
  have hd : Integrable (fun y => gap g*dA g l y) I₀ :=
    ((dA_bd hg l).int.const_mul _).integrableOn
  have hce : Integrable (fun y => c+riseH g r l*exc g y) (volume.restrict (J g l)) :=
    (integrable_const _).add he
  have hcen : Integrable (fun y => c+riseH g r l*exc g y+firstFil g r l*nA g l y) (volume.restrict (J g l)) :=
    hce.add hn
  have hh : (∫ y in J g l, bill g r l y+gap g*dA g l y) ≤
      ∫ y in J g l, c+riseH g r l*exc g y+firstFil g r l*nA g l y+(Y-coreK g r)*M g l y := by
    apply setIntegral_mono_on_ae ((bill_bd r hg l).int.integrableOn.add hd)
      (hcen.add hm) measurableSet_Ioo
    filter_upwards [local_bound a hl] with y h h'
    simp only [Pi.add_apply,c]
    linarith only [h h',hy y h']
  rw [integral_add (bill_bd r hg l).int.integrableOn hd,integral_const_mul,
    integral_add hcen hm,
    integral_add hce hn,integral_add (integrable_const _) he,
    setIntegral_const,smul_eq_mul,massIoo (core_le a hl),integral_const_mul,
    price_mass a hl.le,integral_const_mul,integral_const_mul] at hh
  have hw : (∫ y in J g l, nA g l y) = dM g l := missing_col hg _
  rw [hw] at hh
  exact hh

lemma integrated {Y R : ℝ} (hy : ∀ y, y∈J g l → remPrice g r l y ≤ Y*M g l y + R) :
    billTrace g r l-basePrice g r (σ l)-Strip.L g l*R ≤
      -coreK g r*dM g l+firstFil g r l*dM g l+Y*dM g l := by
  rw [billTrace,domain,split_interval (bill_bd r a.pins.state.meas l).int
    a.pins.order.le (core_le a hl)]
  have he : basePrice g r (σ l) =
      (Strip.L g l+gap g)*priceBase g r l-riseH g r l*(gap g*Strip.L g l-WeightedLayer.total g) := by
    unfold basePrice priceBase Strip.L gap riseH q
    ring
  rw [he]
  linarith only [main_sum a hl hy,band_sum a hl]

lemma trace_corner {Y R : ℝ}
    (hy : ∀ y, y∈J g l → remPrice g r l y ≤ Y/β g l*M g l y + R)
    (hp : 0 < billTrace g r l-basePrice g r (σ l)-Strip.L g l*R) :
    billTrace g r l-basePrice g r (σ l)-Strip.L g l*R ≤
      -coreK g r*α g l*β g l+Large.firstPrice (gap g) (riseH g r l) (cols g l) (α g l)*β g l+
      Y*α g l :=
  corner (missing_nonneg a.pins.state.meas (core_le a hl)) (missing_bound a hl)
    (sub_nonneg.mpr (rows_cap _ (core_le a hl))) (sub_nonneg.mpr (cols_cap _ (core_le a hl)))
    (integrated a hl hy) hp

#print axioms trace_corner


end Colouring.Continuum.Residual.Arms.Step
