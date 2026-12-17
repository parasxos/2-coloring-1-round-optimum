module

public import StrictLiftMatrix

@[expose] public section


/-! W11–W18. On the terminal support, the selected incoming column has the full lower width. -/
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

open Hessian (Law uniform)
open WeightedLayer (selected plateauLength plateauRank)
variable {ρ ν θ ω:I→ℝ} {S H:Set I} {V:Pair→ℝ} {F:I→ℝ} {A B C P τ ε η:ℝ}

def lens (f:Rule):Set I := Iio (lowerCut f) ∩ Iio (lowerCut (flipOuter f))

structure Ceiling (f:Rule) (H:Set I) : Prop where
  cut : ∀ y∈H,lowerCut f<y
  top : ∀ᵐ x:I,x<lowerCut f→∀ y∈H,upperTrace f x<y

variable (d:State f r)
include d
theorem State.low_rise :
    ∀ᵐ x:I,x<r→WeightedLayer.rise f x=0 := by
  filter_upwards [volume.ae_ne (0:I)] with x hx h'
  exact sub_eq_zero.mpr (congrArg Subtype.val
    (le_antisymm (stem_le d.alt d.pin h') (lowerCut_le_upperTrace f (lt_of_le_of_ne x.2.1 hx.symm))))

theorem State.prem_low :
    ∀ᵐ x:I,x<lowerCut f→prem f x=1-q f-WeightedLayer.rise f x := by
  filter_upwards [d.row_value,ae_rev d.active] with x hx hy h'
  have he: Action.col (selected f) x=0 := by
    refine (measureReal_congr (t:=∅) ?_).trans measureReal_empty
    filter_upwards [hy] with y hh
    exact ⟨fun h=>False.elim ((hh h).2.not_gt h'),fun h=>False.elim h⟩
  rw [prem,hx h',he,add_zero]

theorem State.prem_high (hi:Ceiling f H) :
    ∀ᵐ y:I,y∈H→prem f y=q f := by
  filter_upwards [ae_fwd d.active,ae_rev d.nondegenerate] with y hy hx hh
  have he:Action.row (selected f) y=0:=by
    refine (measureReal_congr (t:=∅) ?_).trans measureReal_empty
    filter_upwards [hy] with z hz
    exact ⟨fun h=>False.elim ((hz h).1.not_gt (hi.cut _ hh)),fun h=>False.elim h⟩
  rw [prem,he,zero_add,q,←massIio]
  apply measureReal_congr
  filter_upwards [hx,hi.top] with x h₁ h₂
  exact ⟨fun h=>(h₁.mp h).1,fun h=>h₁.mpr ⟨h,h₂ h y hh⟩⟩

lemma prem_bd : Bounded (prem f) := by
  have hi:=WeightedLayer.selected_meas d.meas
  exact (Bounded.unit (Action.row_meas hi) (fun _=>⟨measureReal_nonneg,(measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩)).add
    (Bounded.unit (Action.col_meas hi) (fun _=>⟨measureReal_nonneg,(measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩))

lemma avg_prem_low (hr:Law S ρ) (hs:S⊆Iio (lowerCut f)) :
    Hessian.avg ρ (prem f)=1-q f-Hessian.avg ρ (WeightedLayer.rise f) := by
  have he:Hessian.avg ρ (prem f)=Hessian.avg ρ (fun x=>1-q f-WeightedLayer.rise f x) := by
    apply integral_congr_ae
    filter_upwards [d.prem_low] with x hx
    by_cases h:x∈S
    · rw [hx (hs h)]
    simp [hr.supp _ h]
  rw [he,Hessian.avg_sub hr.bd (integrable_const _) (rise_bd d.alt).int,Hessian.avg_const,hr.total,one_mul]

lemma avg_prem_high (ht:Law H θ) (hi:Ceiling f H) :
    Hessian.avg θ (prem f)=q f := by
  conv => rhs;rw [←one_mul (q f),←ht.total,←Hessian.avg_const]
  apply integral_congr_ae
  filter_upwards [d.prem_high hi] with x hx
  by_cases h:x∈H
  · rw [hx h]
  simp [ht.supp _ h]

lemma avg_initial (hn:Law (Iio r) ν) :
    Hessian.avg ν (WeightedLayer.rise f)=0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [d.low_rise] with x hx
  by_cases h:x<r
  · simp [hx h]
  simp [hn.supp _ h]

#print axioms avg_initial
#print axioms avg_prem_low
#print axioms avg_prem_high

end Colouring.Continuum.Residual.Arms.Lift
