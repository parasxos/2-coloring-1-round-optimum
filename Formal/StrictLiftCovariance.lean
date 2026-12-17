module

public import StrictLiftScale

@[expose] public section


/-! W11–W18. Transfer both excess areas and probability laws to the reflected normalized child. -/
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

def density (g:Rule) (l:I) (ρ:I→ℝ) (x:I):=Strip.L g l*ρ (ι g l x)

lemma restrict_int (hr:Law (cradle g l) ρ) (F:I→ℝ) :
    (∫ x,ρ x*F x)=(∫ x in J g l,ρ x*F x) := by
  rw [←integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx:x∈J g l
  · rw [indicator_of_mem hx]
  rw [indicator_of_notMem hx,hr.supp _ (fun h=>hx h.1.1),zero_mul]

lemma avg_rescale (h:lowerCut g<σ l) (hr:Law (cradle g l) ρ)
    (hi:Bounded F) {D:I→ℝ} (C:ℝ)
    (he:∀ᵐ x:I,ι g l x∈cradle g l→F (ι g l x)=C*D x) :
    Hessian.avg ρ F=C*Hessian.avg (density g l ρ) D := by
  rw [Hessian.avg,restrict_int hr F,ι_integral h (hr.bd.mul hi),Hessian.avg,←integral_const_mul,
    ←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  by_cases hh:ι g l x∈cradle g l
  · rw [hx hh,density];ring
  simp [density,hr.supp _ hh]

include a b c
theorem lens_map {x:I} (hx:ι g l x∈J g l) :
    ι g l x∈cradle g l ↔ x∈lens (residual g l) := by
  have hh:=(child_gap a c.blocks).1
  obtain ⟨hl,hr⟩:=Swap.cuts a b c (regime a b c)
  exact (and_congr (ι_H (r:=lowerCut (flipOuter (residual g l))) hh hr hx)
    (ι_H (r:=lowerCut (residual g l)) hh hl hx)).trans and_comm

lemma child_density (hr:Law (cradle g l) ρ) :
    Law (lens (residual g l)) (density g l ρ) := by
  have h:=(child_gap a c.blocks).1
  have hp:0<Strip.L g l:=sub_pos.mpr h
  refine ⟨(Bounded.const _).mul (hr.bd.comp (ι_meas h)),fun x=>mul_nonneg hp.le (hr.pos _),?_,?_⟩
  · have he:=restrict_int hr (fun _=>1)
    simp only [mul_one] at he
    rw [ι_integral h hr.bd,hr.total] at he
    unfold density
    rw [integral_const_mul];exact he.symm
  intro x hx
  rw [density,hr.supp _ (fun h=>hx ((lens_map a b c h.1.1).mp h)),mul_zero]

theorem scaled_bonus (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    ∀ᵐ x:I,ι g l x∈cradle g l → extra g l (ι g l x)=
      Strip.L g l^2*(gift (residual g l) r x+gift (flipOuter (residual g l)) r x) := by
  have h:=(child_gap a c.blocks).1
  have hs:=rise_axis a b c (regime a b c) hr
  obtain ⟨hl,hu⟩:=Swap.cuts a b c (regime a b c)
  filter_upwards [hs] with x hx hm
  obtain ⟨hx',hy'⟩:=(lens_map a b c hm.1.1).mp hm
  rw [extra,mul_add]
  congr 1
  · unfold extraL
    rw [local_room a b c hr]
    exact outer_scale h (left_bd a.flat.meas _) (r:=lowerCut (residual g l)) hl
      (hx.2 hy') (hs.mono fun _ hh=>hh.1)
  unfold extraR
  simp_rw [add_comm (rightCost _ _ _) (leftCost _ _ _)]
  rw [local_room a b c hr,sub_right_comm (1+(r:ℝ))]
  exact outer_scale h (right_bd a.flat.meas _) (r:=lowerCut (flipOuter (residual g l))) hu
    (hx.1 hx') (hs.mono fun _ hh=>hh.2)

#print axioms child_density
#print axioms scaled_bonus

end Colouring.Continuum.Residual.Arms.Lift
