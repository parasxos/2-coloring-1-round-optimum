module

public import StrictKernelFinal
public import TreeEndpoints

@[expose] public section


/-! Reflection gives a direct pairing of the four blocks of an end variation. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Hessian
open Collapse

def flipA (p : P) : P := (σ p.1,p.2)
def flipB (p : P) : P := (p.1,σ p.2)
def flipAB (p : P) : P := (σ p.1,σ p.2)
lemma flipA_pres : MeasurePreserving flipA volume volume :=
  unitInterval.measurePreserving_symm.prod (MeasurePreserving.id volume)
lemma flipB_pres : MeasurePreserving flipB volume volume :=
  (MeasurePreserving.id volume).prod unitInterval.measurePreserving_symm
lemma flipAB_pres : MeasurePreserving flipAB volume volume :=
  unitInterval.measurePreserving_symm.prod unitInterval.measurePreserving_symm

lemma fold_map {F : P → ℝ} (hf : Bounded F) {v : P → P} (hv : MeasurePreserving v volume volume) :
    (∫ p, F (v p)) = ∫ p, F p := by
  rw [← integral_map hv.aemeasurable hf.meas.aestronglyMeasurable,hv.map_eq]

lemma fold_square (s : I) {F : P → ℝ} (hf : Bounded F) {c : ℝ}
    (hc : ∀ᵐ p : P, p.1 < s → p.2 < s → F p + F (flipA p) + F (flipB p) + F (flipAB p) = c) :
    (∫ p : P, endWeight s p.1*endWeight s p.2*F p) = (s:ℝ)^2*c := by
  let L := (Iio s).indicator (1 : I→ℝ)
  let H := (Ioi (σ s)).indicator (1 : I→ℝ)
  let G := fun (l r : I→ℝ) (p : P) => l p.1*r p.2*F p
  have hl : Bounded L := Bounded.one.indicator measurableSet_Iio
  have hh : Bounded H := Bounded.one.indicator measurableSet_Ioi
  have hg {l r : I→ℝ} (h : Bounded l) (h' : Bounded r) : Bounded (G l r) :=
    ((h.comp measurable_fst).mul (h'.comp measurable_snd)).mul hf
  have eq : (fun p : P => endWeight s p.1*endWeight s p.2*F p) =
      fun p => G L L p + G H L p + G L H p + G H H p := by
    funext p
    change (L p.1 + H p.1)*(L p.2 + H p.2)*F p = _
    unfold G
    ring
  have hs (x : I) : H (σ x) = L x := by
    simp [H,L,indicator,unitInterval.symm_lt_symm]
  rw [eq,integral_add (((hg hl hl).add (hg hh hl)).add (hg hl hh)).int (hg hh hh).int,
    integral_add ((hg hl hl).add (hg hh hl)).int (hg hl hh).int,
    integral_add (hg hl hl).int (hg hh hl).int,
    ← fold_map (hg hh hl) flipA_pres,← fold_map (hg hl hh) flipB_pres,← fold_map (hg hh hh) flipAB_pres]
  have h₁ := (hg hh hl).comp flipA_pres.measurable
  have h₂ := (hg hl hh).comp flipB_pres.measurable
  have h₃ := (hg hh hh).comp flipAB_pres.measurable
  rw [← integral_add (hg hl hl).int h₁.int,← integral_add ((hg hl hl).add h₁).int h₂.int,
    ← integral_add (((hg hl hl).add h₁).add h₂).int h₃.int]
  have he : (∫ p : P, L p.1 * L p.2 * c) = (s:ℝ)^2*c := by
    rw [integral_mul_const,Measure.volume_eq_prod,integral_prod_mul L L,
      show (∫ x, L x) = (s:ℝ) from (integral_indicator_one measurableSet_Iio).trans (massIio s),sq]
  rw [← he]
  apply integral_congr_ae
  filter_upwards [hc] with p hp
  simp only [G,flipA,flipB,flipAB,hs]
  by_cases hx : p.1 < s
  · by_cases hy : p.2 < s
    · simp [L,hx,hy,indicator]
      exact hp hx hy
    simp [L,indicator,hy]
  simp [L,indicator,hx]

lemma end_dir (s : I) : Tree.Direction (endWeight s) := by
  have he : Bounded (endWeight s) := (Bounded.one.indicator measurableSet_Iio).add
    (Bounded.one.indicator measurableSet_Ioi)
  exact ⟨he.meas,he.bound⟩

end Colouring.Continuum.Hessian
