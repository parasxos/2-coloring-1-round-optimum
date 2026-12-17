module

public import StrictIntervalData
public import StrictPairedExcess

@[expose] public section


/-! R11. A low-mark variation preserves the global mean through every ordered reset. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)


open Removal Colouring.Tree
lemma weighted_equal {Ω : Type} {A B C D : Set Ω} {r : Ω} (h : r∈A \ C ↔ r∈B \ D)
    (hc : r∉C) (hd : r∉D) : A.indicator (1:Ω→ℝ) r = B.indicator (1:Ω→ℝ) r := by
  have he : r∈A ↔ r∈B := by simpa [hc,hd] using h
  by_cases ha : r∈A
  · rw [indicator_of_mem ha,indicator_of_mem (he.mp ha)]
  rw [indicator_of_notMem ha,indicator_of_notMem (mt he.mpr ha)]

lemma same_terms {g h: Rule} {r:I}
    (hm : event g \ retained (event g) r =ᵐ[volume] event h \ retained (event h) r)
    (hj : both (event g) \ both (retained (event g) r) =ᵐ[volume]
      both (event h) \ both (retained (event h) r)) :
    (meanCost (Iic r) (event g) =ᵐ[volume] meanCost (Iic r) (event h)) ∧
    (jointCost (Iic r) (event g) =ᵐ[volume] jointCost (Iic r) (event h)) := by
  constructor
  · filter_upwards [tail_pres.quasiMeasurePreserving.ae hm] with x hx
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : x i.succ ∈ Iic r
    · have he (f:Rule) : (x 1,x 2,x 3) ∉ retained (event f) r := by
        intro he
        apply (show x i.succ ≤ r from h).not_gt
        fin_cases i
        · exact he.2.1.1
        · exact he.2.2.1.1
        exact he.2.2.2.1
      exact congrArg (Removal.mask (Iic r) i.succ x*·) (weighted_equal hx (he _) (he _))
    simp [marginal,Removal.mask,h]
  filter_upwards [order4_pres.quasiMeasurePreserving.ae hj] with x hx
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x i ∈ Iic r
  · have he (f:Rule) : order4 x ∉ both (retained (event f) r) := by
      intro he
      apply (show x i ≤ r from h).not_gt
      fin_cases i
      · exact he.1.2.1.1
      · exact he.2.2.1.1
      · exact he.2.2.2.1.1
      exact he.2.2.2.2.1
    exact congrArg (Removal.mask (Iic r) i x*·) (weighted_equal hx (he _) (he _))
  simp [marginal,Removal.mask,h]

include a b
lemma same_mean (c : Prefix f g h l p) : Tree.M (event g)=Tree.M (event h) := by
  have hg := first_order (event_meas a.flat.meas) (show MeasurableSet (Iic (small g)) from measurableSet_Iic) a.term.sel.best
  have hh := first_order (event_meas c.meas) (show MeasurableSet (Iic (small g)) from measurableSet_Iic) (Split.best c.meas c.opt)
  obtain ⟨hm,hj⟩ := preserved_low a b c
  obtain ⟨hm',hj'⟩ := same_terms hm hj
  rw [integral_congr_ae hm',integral_congr_ae hj'] at hg
  have he := mul_right_cancel₀
    (show volume.real (Iic (small g)) ≠ 0 from (by rw [Removal.int_len]; exact (tpos a.term.sel).ne'))
    (hg.symm.trans hh)
  have he' := le_antisymm (a.term.sel.best _ (event_meas c.meas))
    (Split.best c.meas c.opt _ (event_meas a.flat.meas))
  linarith only [he,he']

#print axioms same_mean


end Colouring.Continuum.Residual
