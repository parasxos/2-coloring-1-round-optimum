module

public import StrictEulerData
public import TreeEulerColumn

@[expose] public section


/-! R10. A trace for the high column charge. The residual incoming
mass must reach the height whenever the residual bit is missing.
This direct threshold avoids choosing a representative at the boundary. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Mark
open ZPlateau Strip Large Arms
open Collapse (Bounded)

variable {f g h : Rule} {e X s m l i j x y : I} {p : Blocks} {n : ℕ}

def defect (g : Rule) (l : I) := {v:Pair | height g l ≤ incoming g g l v}.indicator (1:Pair→ℝ)
def R (g : Rule) (l x : I) := ∫ i in J g l \ Arms.H g l (β g l), defect g l (x,i)
def w (g : Rule) (l i : I) := ∫ x in Arms.H g l (β g l), defect g l (x,i)

lemma band_of_high (g:Rule) (l:I) : MeasurableSet (J g l \ Arms.H g l (β g l)) :=
  measurableSet_Ioo.diff (H_meas ..)
lemma defect_bd (hg:Measurable g) (l:I) : Bounded (defect g l) :=
  Bounded.one.indicator (measurableSet_le measurable_const (incoming_bd g l hg).meas)

lemma rows_bd {F:Pair→ℝ} {S:Set I} (h:Bounded F) (hs:MeasurableSet S) :
    Bounded (fun x => ∫ y in S,F (x,y)) := by
  let V := {v:Pair | v.2∈S}
  have hh := (h.indicator (show MeasurableSet V from hs.preimage measurable_snd)).row
  have he : (fun x => ∫ y in S,F (x,y)) = fun x => ∫ y, V.indicator F (x,y) := by
    funext x
    rw [← integral_indicator hs]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases h : y∈S
    · rw [indicator_of_mem h,indicator_of_mem (show (x,y)∈V from h)]
    rw [indicator_of_notMem h,indicator_of_notMem (show (x,y)∉V from h)]
  rw [he]
  exact hh

lemma R_bd (hg:Measurable g) (l:I) : Bounded (R g l) :=
  rows_bd (defect_bd hg l) (band_of_high ..)

lemma w_bd (hg:Measurable g) (l:I) : Bounded (w g l) :=
  rows_bd ((defect_bd hg l).comp measurable_swap) (H_meas ..)

lemma w_integral (hg:Measurable g) (l:I) :
    (∫ y in J g l \ Arms.H g l (β g l),w g l y) = ∫ y in Arms.H g l (β g l),R g l y := by
  apply integral_integral_swap (f:=fun i x => defect g l (x,i))
  rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  exact ((defect_bd hg l).comp measurable_swap).int.integrableOn

lemma R_nn (g:Rule) (l x:I) : 0 ≤ R g l x := integral_nonneg fun _ => (ind_box _ _).1
lemma w_nn (g:Rule) (l x:I) : 0 ≤ w g l x := integral_nonneg fun _ => (ind_box _ _).1

lemma R_anti (hg:Measurable g) (ha:Alternating g) (l:I) : Antitone (R g l) := by
  intro x y he
  refine setIntegral_mono_on ((defect_bd hg l).comp
    (measurable_const.prodMk measurable_id)).int.integrableOn ((defect_bd hg l).comp
      (measurable_const.prodMk measurable_id)).int.integrableOn (band_of_high g l) ?_
  intro i _
  by_cases hh : height g l ≤ incoming g g l (y,i)
  · have hl : height g l ≤ incoming g g l (x,i) := by
      refine hh.trans (setIntegral_mono_on ((Collapse.bbits hg).comp
        (measurable_id.prodMk measurable_const)).int.integrableOn ((Collapse.bbits hg).comp
          (measurable_id.prodMk measurable_const)).int.integrableOn measurableSet_Ioo ?_)
      intro z _
      by_cases hw : g (z,y,i)=true
      · rw [Hessian.W_true hw,Hessian.W_true (Bool.le_iff_imp.mp (ha le_rfl he le_rfl) hw)]
      exact (Hessian.W_false hw).trans_le (bits_bounds g _).1
    rw [defect,indicator_of_mem (show (y,i)∈{v:Pair | height g l ≤ incoming g g l v} from hh),
      indicator_of_mem (show (x,i)∈{v:Pair | height g l ≤ incoming g g l v} from hl)]
    exact le_rfl
  rw [defect,indicator_of_notMem (show (y,i)∉{v:Pair | height g l ≤ incoming g g l v} from hh)]
  exact (ind_box _ _).1

#print axioms R_anti
#print axioms w_integral
end Colouring.Continuum.Residual.Mark
