module

public import StrictCornerKernel
public import SharpHessianLaw

@[expose] public section


/-! W09. Averaging against bounded densities entirely avoids the diagonal. -/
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

open Hessian (W W_false W_true K F₂ Z kernel)
open ResetData
variable (d:Regime g h l)

variable (hw:σ l<w) (hu:∀ᵐ i,σ l < i → i<w → p.lo i=σ l ∧ p.hi i=w)

open Hessian (Law pair pair_int pair_ge pair_le pair_symm separable pair_sub_left
  pair_sub_right dir kernel_quad kernel_polar)
variable {S T:Set I} {ρ ν θ:I→ℝ}
lemma separated (hh:Measurable h) (hr:Law S ρ) (hn:Law T ν) {A:I→ℝ} {C:ℝ}
    (hi:Integrable A volume)
    (he:∀ᵐ v:Pair,v.1∈S → v.2∈T → C+A v.1+A v.2=kernel h v.1 v.2) :
    pair h ρ ν=C+Hessian.avg ρ A+Hessian.avg ν A := by
  have hw := ((integrable_const C).add hi)
  have hl := pair_le hh hr hn (a:=fun x=>C+A x) hw hi (he.mono fun _ hv hx hy => (hv hx hy).ge)
  have hu := pair_ge hh hr hn (a:=fun x=>C+A x) hw hi (he.mono fun _ hv hx hy => (hv hx hy).le)
  rw [le_antisymm hl hu,Hessian.avg_add hr.bd (integrable_const _) hi,Hessian.avg_const,hr.total,one_mul]

lemma lowCharge_bd (hg:Measurable g) (l:I) : Bounded (lowCharge g l) :=
  ((Bounded.const _).mul (right_bd hg l)).add ((Bounded.const _).mul (left_bd hg l))

def anchored (h:Rule) (ρ:I→ℝ) (i:I) := Hessian.avg ρ (fun x => kernel h x i)

lemma anchored_bd (hh:Measurable h) (hr:Bounded ρ) : Bounded (anchored h ρ) :=
  ((hr.comp measurable_snd).mul ((Hessian.kernel_bd hh).comp measurable_swap)).row

lemma pair_law (hh:Measurable h) (hr:Bounded ρ) (hn:Bounded ν) :
    pair h ρ ν=Hessian.avg ν (anchored h ρ) := by
  unfold pair anchored Hessian.avg
  erw [Measure.volume_eq_prod,integral_prod_symm _ (pair_int hh hr hn)]
  apply integral_congr_ae
  filter_upwards with i
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

def signal (g h:Rule) (l:I) (ρ ν:I→ℝ) (i:I) :=
  anchored h ρ i-anchored h ν i-Hessian.avg ρ (lowCharge g l)
include a b c d hw hu
theorem mixed_probability (hr:Law S ρ) (hs:S⊆narrow g l) (hn:Law (initial g l) ν)
    {ε:ℝ} (he:∀ x∈S,∀ y∈S,toll g l x y≤ε) :
    ∀ᵐ i, i∈E₁ l w →
      -ε ≤ pair h (ρ-ν) (ρ-ν) ∧ pair h (ρ-ν) ν = signal g h l ρ ν i := by
  have hh := c.blocks.meas
  have hj := initial_narrow a b c d
  have hc := (lowCharge_bd a.flat.meas l).int
  have h₀ : Hessian.avg ν (lowCharge g l)=0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hj] with x hx
    by_cases h:x∈initial g l
    · simp [lowCharge,(hx h).2.1,(hx h).2.2]
    simp [hn.supp x h]
  filter_upwards [anchored_kernel a b c d hw hu] with i hi hi'
  obtain ⟨C,hC⟩ := hi hi'
  have hu := (Hessian.kernel_bd hh).comp (show Measurable (fun x:I=>(x,i)) by fun_prop)
  have ht : Integrable (axisKernel g h l i) volume := hu.int.sub hc
  have h₁ := separated hh hr hn (C:=C) ht (by
    filter_upwards [hC,measurePreserving_snd.quasiMeasurePreserving.ae hj] with v hv hj hx hy
    exact (hv (hs hx).1 (initial_cradle d hy)).2 (hs hx) (hj hy).1 (.inr hy))
  have h₂ := separated hh hn hn (C:=C) ht (by
    filter_upwards [hC,measurePreserving_fst.quasiMeasurePreserving.ae hj,
      measurePreserving_snd.quasiMeasurePreserving.ae hj] with v hv hi hj hx hy
    exact (hv (initial_cradle d hx) (initial_cradle d hy)).2 (hi hx).1 (hj hy).1 (.inr hy))
  have h₃ := pair_ge hh hr hr (a:=fun x=> C-ε+axisKernel g h l i x)
    ((integrable_const _).add ht) ht (by
      filter_upwards [hC] with v hv hx hy
      linarith only [(hv (hs hx).1 (hs hy).1).1,he _ hx _ hy])
  rw [Hessian.avg_add hr.bd (integrable_const _) ht,Hessian.avg_const,hr.total,one_mul] at h₃
  have ht' (φ:I→ℝ) (hφ:Bounded φ) : Hessian.avg φ (axisKernel g h l i) =
      anchored h φ i-Hessian.avg φ (lowCharge g l) := Hessian.avg_sub hφ hu.int hc
  erw [pair_sub_left hh hr.bd hn.bd (hr.bd.sub hn.bd),pair_sub_right hh hr.bd hr.bd hn.bd,
    pair_sub_right hh hn.bd hr.bd hn.bd,pair_sub_left hh hr.bd hn.bd hn.bd,pair_symm h ν ρ,h₁,h₂]
  refine ⟨by linarith only [h₃],?_⟩
  rw [ht' ρ hr.bd,ht' ν hn.bd,h₀,signal]
  ring

#print axioms mixed_probability


end Colouring.Continuum.Residual.Arms
