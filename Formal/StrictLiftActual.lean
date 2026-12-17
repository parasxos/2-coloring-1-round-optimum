module

public import StrictLiftBonus
public import TreeSegmentMixed
public import TreeSegmentHH

@[expose] public section


/-! W11–W18. Exact terminal actions before and after the projection pins. -/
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

def terminal (f:Rule):Set I:=Ioi (plateauRank (flipOuter f))

variable (d:Swap.Ready f r)
include d
lemma top_law : Law (terminal f) (uniform (terminal f)) :=
  Hessian.uniform_law measurableSet_Ioi (by rw [terminal,mass_upper];exact sub_pos.mpr d.fit.top) (subset_refl _)

lemma top_cover : Ceiling f (terminal f) ∧ Ceiling (flipOuter f) (terminal f) := by
  constructor
  · refine ⟨fun _ h=> d.fit.left.trans_lt (d.order.trans h),?_⟩
    filter_upwards [d.cap] with x hx h y hy
    exact (hx (h.trans_le d.fit.left)).trans_lt hy
  refine ⟨fun _ h=> d.fit.right.trans_lt h,?_⟩
  filter_upwards [d.fit.short] with x hx h y hy
  exact (hx (h.trans_le d.fit.right)).trans_lt hy

lemma cover (hk:f=g ∨ f=flipOuter g) : Ceiling g (terminal f) := by
  rcases hk with rfl|rfl
  · exact (top_cover d).1
  exact (top_cover d).2

lemma actual_high (s:State f r) (ht:Law (terminal f) θ) :
    HH f r (plateauLength (flipOuter f)) ≤ matrix (self f r) θ θ :=
  mat_high s ht (terminal_lower d)

lemma actual_base (s:State f r) (hn:Law (Iio r) ν) (ht:Law (terminal f) θ)
    (hc:∀ᵐ z:I,lowerCut f<z→tailWidth f z≤P) :
    matrix (bridge f r) ν θ=mix f r := by
  apply mat_fixed hn ht
  filter_upwards [terminal_mixed d hc,measurePreserving_fst.quasiMeasurePreserving.ae s.low_rise,
    measurePreserving_fst.quasiMeasurePreserving.ae s.flip.low_rise] with p hp hv hw hx hy
  exact (hp ((show p.1<r from hx).trans s.left) ((show p.1<r from hx).trans s.right) hy).2.1 (hv hx) (hw hx)

lemma actual_cost (s:State f r) (hr:Law (short f r) ρ) (ht:Law (terminal f) θ)
    (hc:∀ᵐ z:I,lowerCut f<z→tailWidth f z≤P) :
    matrix (bridge f r) ρ θ≤ fixed f r ρ (plateauLength (flipOuter f)) P := by
  rw [fixed,←tip_eq hr s.alt]
  apply mat_upper hr ht (bridge_bd s.meas r) (tip_bd s.alt ..)
  filter_upwards [terminal_mixed d hc] with p hp hx hy
  exact (hp (short_left d hx) hx.1 hy).1

lemma actual_exact (he:plateauRank f=lowerCut f) :
    Forcing f r (terminal f) (plateauLength (flipOuter f)) 0 := by
  have hc:∀ᵐ z:I,lowerCut f<z→tailWidth f z≤1 :=
    Eventually.of_forall fun _ _=>(tailWidth_box _ _).2
  filter_upwards [terminal_mixed d hc,terminal_lower d] with p hp hh hy
  refine ⟨fun hx=>by rw [sub_zero];exact hh hx hy,?_⟩
  intro hx hx'
  rw [tip,sub_neg_eq_add,show bridge f r p=_ from (hp hx hx' hy).2.2 he]
  change |(mix f r-_-_)-(mix f r-_-_)|≤(0:ℝ)
  rw [sub_self,abs_zero]

#print axioms actual_exact
#print axioms actual_cost

end Colouring.Continuum.Residual.Arms.Lift
