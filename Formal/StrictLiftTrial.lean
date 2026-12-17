module

public import StrictLiftPrepared

@[expose] public section


/-! W11–W18. At every signed time, identify the scaled child payoff and the moving polynomial. -/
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
variable {τ R:ℝ} (hd:Prepared (residual g l) v τ R)
include a b c hd
set_option maxHeartbeats 600000 in
theorem trial (hr:Strip.L g l*(r:ℝ)=cRank g l) (μ x:ℝ) :
    let N:=1/u g
    let A:=Strip.L g l
    let z:=Large.gap g
    let e:=bCut f
    let Q:=Cubic.Q N (z/u g) (e/u g)
    (∫ p,Tree.power₄ (weight (adjusted g l τ μ v) x) p*Tree.payoff 1 (event h) p) =
      A^4*value (weight (shrink g l v) x) univ (bits (residual g l)) (1-(r:ℝ)+(2/A)*x)+
      base N (u g+(2+μ)*x) (z+μ*x) (A+(τ+2)*x) (e*((l:ℝ)+rate N τ μ*x)/l)
        (β g l+(τ+1)*x) (U g l+(τ*(A-β g l)+A)*x+(τ+1)*x^2-x*(A*R)) Q := by
  intro N A z e Q
  have hp:=upos a.term.sel
  have ha:0<Strip.L g l:=sub_pos.mpr (child_gap a c.blocks).1
  let w:=weight (adjusted g l τ μ v) x
  have hb:=patch_bd hd.bound g l τ μ
  have hw:=wt_bd hb x
  have hn : N*u g=1:=one_div_mul_cancel hp.ne'
  have ht:mass w univ=N*(u g+(2+μ)*x) := by
    rw [mass_shift hb,probReal_univ,total_rate a c hd.bound hd.total]
    unfold N at *
    linarith only [hn]
  have hz:mass w (Strip.band g)=z+μ*x := by
    rw [mass_shift hb,band_rate a c,band_mass a.term.sel]
    unfold z Large.gap;ring
  have hm:mass w (J g l)=A+(τ+2)*x := by
    rw [mass_shift hb,interior_rate a c hd.bound hd.total,massIoo (child_gap a c.blocks).1.le]
    unfold A Strip.L q;ring
  have hu:mass w (core g)-mass w (low g)=u g+(2+μ)*x+mass w (Strip.band g) := by
    have hh:mass w (low g)=t g+x*rise N μ := by
      rw [mass_shift hb,low_rate a,show volume.real (low g)=t g from massIio _]
    have hk:mass w univ=mass w (low g)+mass w (core g):=mass_rank hw _
    rw [ht,hh] at hk
    rw [hz,hh]
    have hi:u g+2*t g+z=1:=by unfold u z Large.gap;ring
    unfold rise at *
    linarith only [hk,hn,hi]
  let θ:=1+x*(rate N τ μ/(l:ℝ))
  have hl:(l:ℝ)*θ=((1/u g)*(u g+(2+μ)*x)-(u g+(2+μ)*x)-mass w (Strip.band g))/2-
      (mass w (J g l)-(u g+(2+μ)*x)) := by
    have hh:1-u g-z=2*((l:ℝ)+A-u g) := by
      unfold A Strip.L z Large.gap u
      rw [unitInterval.coe_symm_eq];ring
    rw [hz,hm]
    have he:(l:ℝ)*θ=l+rate N τ μ*x:=by
      have hh:=strip_positive a c
      unfold θ
      field_simp
    rw [he]
    unfold rate N at *
    linarith only [hh,hn]
  have he:∀ᵐ y:I,σ l<y→w y=θ := by
    filter_upwards [prior_rate a c v τ μ] with y hy h'
    exact congrArg (fun z=>1+x*z) (hy h')
  have hk:u g+(2+μ)*x-(z+μ*x)=Strip.L g l*(1-(r:ℝ)+(2/Strip.L g l)*x) := by
    have hi:=Swap.charge hr
    have hh:Strip.L g l*(2/Strip.L g l)=2:=mul_div_cancel₀ _ ha.ne'
    unfold z Large.gap u at *
    linarith only [hi,congrArg (·*x) hh]
  have hθ : bCut f*θ=e*((l:ℝ)+rate N τ μ*x)/l := by
    have hh:=strip_positive a c
    unfold θ e
    field_simp
  rw [total a b c hw he ht hu hl,hz,hm,hk,hθ,moved_cut a b c hd,moved_area a b c hd,
    inner_value a c hw (wt_bd (shrink_bd g l hd.bound) _) (weight_pull a c τ μ x v)]

#print axioms trial

end Colouring.Continuum.Residual.Arms.Lift
