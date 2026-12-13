import StrictAnchorChord

/-! W00. Localization of a continuous law inequality uses support of the joint pushforward. -/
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

lemma avg_within {F:I→ℝ} {a ε:ℝ} (hr:Law S ρ) (hi:Integrable F volume)
    (he:∀ x∈S,dist (F x) a < ε) : dist (Hessian.avg ρ F) a ≤ ε := by
  have hh (x:I) (hx:x∈S) := abs_lt.mp (Real.dist_eq _ _ ▸ he x hx)
  rw [Real.dist_eq,abs_le]
  constructor
  · rw [le_sub_iff_add_le]
    exact hr.le_avg hi (Eventually.of_forall fun x hx => (lt_sub_iff_add_lt.mp (hh x hx).1).le)
  rw [sub_le_iff_le_add]
  exact hr.avg_le hi (Eventually.of_forall fun x hx => (sub_lt_iff_lt_add.mp (hh x hx).2).le)

theorem law_localize {A B C:I→ℝ} (ha:Bounded A) (hb:Bounded B) (hc:Bounded C)
    (hs:MeasurableSet S) {U:Set (ℝ×ℝ×ℝ)} (hu:IsClosed U)
    (hl:∀ ρ:I→ℝ, Law S ρ → (Hessian.avg ρ A,Hessian.avg ρ B,Hessian.avg ρ C)∈U) :
    ∀ᵐ x:I,x∈S → (A x,B x,C x)∈U := by
  let F:=fun x=>(A x,B x,C x)
  have hm : Measurable F := ha.meas.prodMk (hb.meas.prodMk hc.meas)
  let μ:=volume.restrict S
  have hf : Measure.QuasiMeasurePreserving F μ (μ.map F) := ⟨hm,Measure.AbsolutelyContinuous.rfl⟩
  have hf' : ∀ᵐ x∂volume.restrict S,F x∈(μ.map F).support :=
    hf.ae Measure.support_mem_ae
  rw [ae_restrict_iff' hs] at hf'
  filter_upwards [hf'] with x hx h'
  by_contra hn
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hu.isOpen_compl (F x) hn
  let V:=Metric.ball (F x) (ε/2)
  let T:=F ⁻¹' V ∩ S
  have hv : MeasurableSet V := Metric.isOpen_ball.measurableSet
  have ht : MeasurableSet T := (hv.preimage hm).inter hs
  have h₀ : 0<volume.real T := by
    have hh := (Measure.mem_support_iff_forall _).mp (hx h') V
      (Metric.ball_mem_nhds _ (half_pos hε))
    rw [Measure.map_apply hm hv,show μ=volume.restrict S from rfl,
      Measure.restrict_apply (hv.preimage hm)] at hh
    exact ENNReal.toReal_pos hh.ne' (measure_ne_top _ _)
  let ρ:=Hessian.uniform T
  have hρ:=Hessian.uniform_law ht h₀ subset_rfl
  have hw (y:I) (hy:y∈T) : dist (A y) (A x)<ε/2 ∧ dist (B y) (B x)<ε/2 ∧ dist (C y) (C x)<ε/2 := by
    have h : dist (F y) (F x)<ε/2 := hy.1
    simpa only [F,Prod.dist_eq,max_lt_iff] using h
  have hh : (Hessian.avg ρ A,Hessian.avg ρ B,Hessian.avg ρ C) ∈ Metric.ball (F x) ε := by
    rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq]
    exact lt_of_le_of_lt (max_le (avg_within hρ ha.int (fun y hy => (hw y hy).1))
      (max_le (avg_within hρ hb.int (fun y hy => (hw y hy).2.1))
        (avg_within hρ hc.int (fun y hy => (hw y hy).2.2)))) (half_lt_self hε)
  exact hball hh (hl ρ (Hessian.uniform_law ht h₀ inter_subset_right))

#print axioms law_localize


end Colouring.Continuum.Residual.Arms
