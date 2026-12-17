module

public import StrictSupportContact

@[expose] public section


/-! W02. Integrate the occupied part of each arm to derive the support obstructions. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)


include a b c
theorem obstruction_left :
    ∀ᵐ y:I,y∈leftSet g l →
      height g l*i₀ g l*(α g l-nA g l y) ≤ (nA g l y-height g l)*B₀ g l := by
  filter_upwards [ae_rev (trace_cost a b c),left_arm a b c] with y hy hl hx
  have he : (∫ x in rightSet g l,height g l*i₀ g l*centralTrace g l (x,y)) ≤
      ∫ x in rightSet g l,(nA g l y-height g l)*rightCost g l x := by
    refine setIntegral_mono_on_ae (((central_bd a.flat.meas _).comp
      (measurable_id.prodMk measurable_const)).int.const_mul _).integrableOn
      ((right_bd a.flat.meas l).int.const_mul _).integrableOn (H_meas _ _ _) ?_
    filter_upwards [hy,right_range a b c] with x hh hr hu
    by_cases h : threshold g (x,y)<σ l
    · simp only [centralTrace,indicator_of_mem
        (show (x,y)∈{p | threshold g p<σ l} from h),Pi.one_apply,mul_one]
      exact (hh hu hx h).1
    rw [centralTrace,indicator_of_notMem
      (show (x,y)∉{p | threshold g p<σ l} from h),mul_zero]
    exact mul_nonneg (sub_nonneg.mpr (hl hx).1.le) (hr hu).1
  rwa [integral_const_mul,integral_const_mul,mass_col a c hx.1] at he

theorem obstruction_right :
    ∀ᵐ x:I,x∈rightSet g l →
      (kLength g l x-j₀ g l-Large.gap g)*(β g l-M g l x) ≤ A₀ g l := by
  filter_upwards [ae_fwd (trace_cost a b c)] with x hx hy
  have he : (∫ y in leftSet g l,(kLength g l x-j₀ g l-Large.gap g)*centralTrace g l (x,y)) ≤
      ∫ y in leftSet g l,leftCost g l y := by
    refine setIntegral_mono_on_ae (((central_bd a.flat.meas _).comp
      (measurable_const.prodMk measurable_id)).int.const_mul _).integrableOn
      (left_bd a.flat.meas l).int.integrableOn (H_meas _ _ _) ?_
    filter_upwards [hx,left_range a b c] with y hh hr hu
    by_cases h : threshold g (x,y)<σ l
    · simp only [centralTrace,indicator_of_mem
        (show (x,y)∈{p | threshold g p<σ l} from h),Pi.one_apply,mul_one]
      linarith only [(hh hy hu h).2]
    rw [centralTrace,indicator_of_notMem
      (show (x,y)∉{p | threshold g p<σ l} from h),mul_zero]
    exact (hr hu).1
  rwa [integral_const_mul,mass_row a c hy.1] at he

omit a b c in
lemma obstruct {z h j β q T A:ℝ} (hz:0<z) (ha:0≤A) (hp:h<q) (hj:0 < j)
    (hj':j=β-h-z) (he:j*q≤(q-h)*T) (hh:(T-j-z)*(β-q)≤A)
    (ht:z*A < j*(h*j-z^2)) : h+z<q := by
  by_contra! h'
  have hv : 0<h*j-z^2 := pos_of_mul_pos_right ((mul_nonneg hz.le ha).trans_lt ht) hj.le
  have h₀ : 0≤T-j := by
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hp)
    linarith only [he,hv,sq_nonneg z]
  have h₁ : h*j-z^2≤z*(T-j-z) := by
    linarith only [mul_nonneg (sub_nonneg.mpr h') h₀,he]
  have h₂ : j≤β-q := by linarith only [hj',h']
  have h₃ : 0≤T-j-z := (pos_of_mul_pos_right (hv.trans_le h₁) hz.le).le
  linarith only [ht,mul_le_mul_of_nonneg_left h₁ hj.le,
    mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h₂ h₃).trans hh) hz.le]

#print axioms obstruction_left
#print axioms obstruction_right
#print axioms obstruct


end Colouring.Continuum.Residual.Arms
