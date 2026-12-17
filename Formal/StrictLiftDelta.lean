module

public import StrictLiftRates

@[expose] public section


/-! W11–W18. Changes of total length and residual length. -/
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
variable (hv:Bounded v) {τ:ℝ} (hd:(∫ z,v z)=τ+2)

include a c
lemma strip_positive : 0<(l:ℝ) := by
  rw [c.depth]
  exact mul_pos (by exact_mod_cast (show 0<n from lt_of_lt_of_le (by norm_num) c.count)) a.active.bpos
include hv hd
lemma interior_rate (μ:ℝ) :
    mass (adjusted g l τ μ v) (J g l)=τ+2 := by
  have hq:=(child_gap a c.blocks).1
  have hl : 0<Strip.L g l:=sub_pos.mpr hq
  rw [mass,ι_integral hq (patch_bd hv ..),integral_congr_ae (child_rate a c v τ μ),
    integral_div,hd,mul_div_cancel₀ _ hl.ne']

lemma total_rate (μ:ℝ) :
    mass (adjusted g l τ μ v) univ=(1/u g)*(2+μ) := by
  let w:=adjusted g l τ μ v
  have hw:=patch_bd hv g l τ μ
  have hq:=(child_gap a c.blocks).1
  have hh : high g=ᵐ[volume] J g l ∪ Ioi (σ l) := by
    filter_upwards [volume.ae_ne (σ l)] with x he
    exact ⟨fun h=>he.lt_or_gt.imp (fun hx=>⟨h,hx⟩) id,
      fun h=>h.elim And.left (fun h=>hq.trans h)⟩
  have he : mass w (Ioi (σ l))=rate (1/u g) τ μ := by
    rw [mass,setIntegral_congr_ae measurableSet_Ioi (g:=fun _=>rate (1/u g) τ μ/(l:ℝ))
      (prior_rate a c v τ μ),setIntegral_const,smul_eq_mul,show volume.real (Ioi (σ l))=(l:ℝ)
        from by rw [ResetData.length,unitInterval.coe_symm_eq];ring,
      mul_div_cancel₀ _ (strip_positive a c).ne']
  have hu : Disjoint (J g l) (Ioi (σ l)) := disjoint_left.mpr fun _ h h' => h.2.not_gt h'
  rw [mass_rank hw (small g),low_rate a,core_mass hw a.term.sel,band_rate a c,
    mass_add hw measurableSet_Ioi hu hh,interior_rate a c hv hd,he,rate,rise]
  ring

#print axioms total_rate

end Colouring.Continuum.Residual.Arms.Lift
