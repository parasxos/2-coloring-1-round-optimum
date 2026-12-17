module

public import StrictAnchorBounded

@[expose] public section


/-! W00. Integrate the general low comparison and exact mixed payoff over arbitrary laws. -/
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

lemma split_ge (hh:Measurable h) (hg:Measurable g) (hr:Law S ρ) {A:I→ℝ} {C:ℝ}
    (hi:Bounded A)
    (he:∀ᵐ v:Pair,v.1∈S → v.2∈S →
      C+A v.1+A v.2-toll g l v.1 v.2≤kernel h v.1 v.2) :
    C+2*Hessian.avg ρ A-2*Hessian.avg ρ (rightCost g l)*Hessian.avg ρ (leftCost g l) ≤ pair h ρ ρ := by
  let U:=fun v:Pair=> C+A v.1+A v.2
  have ha:= (Bounded.const C).add hi
  have hu : Bounded U := (ha.comp measurable_fst).add (hi.comp measurable_snd)
  have ht := toll_bd hg l
  have hw := (hr.bd.comp (measurable_fst (β:=I))).mul (hr.bd.comp measurable_snd)
  have hh := hr.compare hr (hu.sub ht).int (Hessian.kernel_int hh) he
  change (∫ v:Pair,ρ v.1*ρ v.2*(U v-toll g l v.1 v.2)) ≤ pair h ρ ρ at hh
  simp_rw [mul_sub] at hh
  erw [integral_sub (hw.mul hu).int (hw.mul ht).int,toll_bill hg _ hr.bd] at hh
  unfold U at hh
  rw [separable hr.bd hr.bd ha.int hi.int,Hessian.avg_add hr.bd (integrable_const _) hi.int,
    Hessian.avg_const,hr.total,one_mul,mul_one,one_mul] at hh
  linarith only [hh]

lemma split_exact (hh:Measurable h) (hr:Law S ρ) (hn:Law T ν) {A B:I→ℝ} {C:ℝ}
    (hi:Integrable A volume) (hb:Integrable B volume)
    (he:∀ᵐ v:Pair,v.1∈S → v.2∈T → C+A v.1+B v.1+A v.2=kernel h v.1 v.2) :
    pair h ρ ν=C+Hessian.avg ρ A+Hessian.avg ρ B+Hessian.avg ν A := by
  have hw := ((integrable_const C).add hi)
  have hl := pair_le hh hr hn (a:=fun x=>C+A x+B x) (hw.add hb) hi
    (he.mono fun _ hv hx hy => (hv hx hy).ge)
  have hu := pair_ge hh hr hn (a:=fun x=>C+A x+B x) (hw.add hb) hi
    (he.mono fun _ hv hx hy => (hv hx hy).le)
  erw [le_antisymm hl hu,Hessian.avg_add hr.bd hw hb,Hessian.avg_add hr.bd
    (integrable_const _) hi,Hessian.avg_const,hr.total,one_mul]

#print axioms split_ge
#print axioms split_exact


end Colouring.Continuum.Residual.Arms
