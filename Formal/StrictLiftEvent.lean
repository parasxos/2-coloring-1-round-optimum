import StrictLiftLower

/-! W11–W18. The retained events express both moments as integrals of the product density. -/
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

def solo (v:I→ℝ) (E:Tree.Event) := ∫ u in E,power₃ v u
def duo (v:I→ℝ) (E:Tree.Event) := ∫ u in Tree.both E,Tree.power₄ v u
def gain (v:I→ℝ) (E:Tree.Event) (k:ℝ) := k*solo v E-duo v E
variable (hv:Bounded v)

lemma alone (hh:Measurable h) (g:Rule) (i:I) (v:I→ℝ) :
    solo v (piece g h i)=triple v (tailSet g i) (missing h) := by
  have he:MeasurableSet ((event h)ᶜ) := (event_meas hh).compl
  have hm:MeasurableSet (hcube (tailSet g i)) := measurableSet_Ioo.prod
    (measurableSet_Ioo.prod measurableSet_Ioo)
  rw [solo,piece,←Measure.restrict_restrict he]
  rw [triple,←integral_indicator he]
  apply integral_congr_ae
  filter_upwards with p
  by_cases h':p∈event h <;> simp [missing,bits,indicator,h']

include hv
lemma both_hits (hh:Measurable h) (g:Rule) (i:I) :
    duo v (piece g h i)=joint v (tailSet g i) (missing h) := by
  have he:=Tree.both_meas (event_meas hh).compl
  erw [duo,piece,OneFlat.both_cube (event h)ᶜ (tailSet g i),←Measure.restrict_restrict he,←integral_indicator he,
    joint_cube hv measurableSet_Ioo (show Bounded (missing h) from paid_bd hh)]
  apply integral_congr_ae
  filter_upwards with p
  by_cases h₁: Tree.left p∈event h <;> by_cases h₂:p.2∈event h <;>
    simp [Tree.both,missing,bits,h₁,h₂,indicator]

lemma actual (hh:Measurable h) (g:Rule) (k:ℝ) :
    gain v (piece g h 1) k=value v (core g) (missing h) k := by
  have he : tailSet g 1=ᵐ[volume]core g := by
    filter_upwards [volume.ae_ne (1:I)] with x hx
    exact propext ⟨And.left,fun h=>⟨h,lt_of_le_of_ne x.2.2 hx⟩⟩
  have he' : tailSet g 1 ×ˢ tailSet g 1=ᵐ[volume]core g ×ˢ core g := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae he,
      measurePreserving_snd.quasiMeasurePreserving.ae he] with p hx hy
    exact propext (and_congr (iff_of_eq hx) (iff_of_eq hy))
  have he'' : hcube (tailSet g 1)=ᵐ[volume] hcube (core g) := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae he,
      measurePreserving_snd.quasiMeasurePreserving.ae he'] with p hx hy
    exact propext (and_congr (iff_of_eq hx) (iff_of_eq hy))
  erw [gain,alone hh,both_hits hv hh,value,triple,triple,joint,joint,box,box,
    setIntegral_congr_set he'',setIntegral_congr_set he']
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  rw [before,before,after,after,setIntegral_congr_set he,setIntegral_congr_set he]

#print axioms actual


end Colouring.Continuum.Residual.Arms.Lift
