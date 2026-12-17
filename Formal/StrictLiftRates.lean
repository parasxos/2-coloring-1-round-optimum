module

public import StrictLiftMap

@[expose] public section


/-! W11–W18. Signed changes to the low class, band, residual and equal-width strips. -/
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

open Hessian (W W_false W_true)
variable {v:I→ℝ} {S T₁ T₂:Set I} {V:Pair→ℝ} {F:T→ℝ}

open Colouring.Tree (weight)
open Swap (back back_meas back_ι)
def rate (N τ μ:ℝ) := -τ+(N-1)+N*μ/2
def rise (N μ:ℝ) := (N*(2+μ)-(2+μ)-μ)/2
def adjusted (g:Rule) (l:I) (τ μ:ℝ) (v:I→ℝ) (z:I) :=
  if z<small g then rise (1/u g) μ/t g
  else if z<lowerCut g then μ/Large.gap g
  else if z<σ l then v (back g l z)/Strip.L g l
  else rate (1/u g) τ μ/(l:ℝ)

variable {τ μ:ℝ}

lemma patch_bd (hv:Bounded v) (g:Rule) (l:I) (τ μ:ℝ) : Bounded (adjusted g l τ μ v) := by
  have he (q:I) {V W:I→ℝ} (hx:Bounded V) (hy:Bounded W) :
      Bounded (fun z=>if z<q then V z else W z) := by
    obtain ⟨A,hA⟩:=hx.bound
    obtain ⟨B,hB⟩:=hy.bound
    refine ⟨Measurable.ite measurableSet_Iio hx.meas hy.meas,max A B,?_⟩
    intro x
    split
    · exact (hA x).trans (le_max_left ..)
    exact (hB x).trans (le_max_right ..)
  have hc : Bounded (fun z=>v (back g l z)/Strip.L g l) := by
    simp_rw [div_eq_mul_inv]
    exact (hv.comp (back_meas ..)).mul (Bounded.const _)
  exact he _ (Bounded.const _) (he _ (Bounded.const _)
    (he _ hc (Bounded.const _)))

include a c
omit c in
lemma low_rate (v:I→ℝ) (τ μ:ℝ) :
    mass (adjusted g l τ μ v) (low g)=rise (1/u g) μ := by
  have he : ∀ᵐ z:I, z∈low g→adjusted g l τ μ v z=rise (1/u g) μ/t g :=
    Eventually.of_forall fun _ h=>ite_eq_left h
  rw [mass,setIntegral_congr_ae measurableSet_Iio (g:=fun _=>rise (1/u g) μ/t g) he,
    setIntegral_const,smul_eq_mul,show volume.real (low g)=t g from massIio _,
    mul_div_cancel₀ _ (tpos a.term.sel).ne']

lemma band_rate (v:I→ℝ) (τ μ:ℝ) :
    mass (adjusted g l τ μ v) (Strip.band g)=μ := by
  have he : ∀ᵐ z:I, z∈Strip.band g→adjusted g l τ μ v z=μ/Large.gap g := by
    filter_upwards with z h
    rw [adjusted,ite_eq_right h.1.not_gt,ite_eq_left h.2]
  rw [mass,setIntegral_congr_ae measurableSet_Ioo (g:=fun _=>μ/Large.gap g) he,
    setIntegral_const,smul_eq_mul,show volume.real (Strip.band g)=Large.gap g from band_mass a.term.sel,
    mul_div_cancel₀ _ (d_pos a c).ne']

lemma prior_rate (v:I→ℝ) (τ μ:ℝ) :
    ∀ᵐ z:I, σ l<z→adjusted g l τ μ v z=rate (1/u g) τ μ/(l:ℝ) := by
  filter_upwards with z hz
  have he:=(child_gap a c.blocks).1.trans hz
  rw [adjusted,ite_eq_right (a.term.sel.orient.trans_lt he).not_gt,ite_eq_right he.not_gt,ite_eq_right hz.not_gt]

lemma child_rate (v:I→ℝ) (τ μ:ℝ) :
    ∀ᵐ z:I, adjusted g l τ μ v (ι g l z)=v z/Strip.L g l := by
  have hq:=(child_gap a c.blocks).1
  filter_upwards [ι_mem hq] with z hz
  rw [adjusted,ite_eq_right (a.term.sel.orient.trans_lt hz.1).not_gt,ite_eq_right hz.1.not_gt,
    ite_eq_left hz.2,back_ι hq hz]

#print axioms patch_bd
#print axioms child_rate

end Colouring.Continuum.Residual.Arms.Lift
