module

public import TreeFlatChord

@[expose] public section


/-! A14. Integrate the improved band estimate over the two faces. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip

variable {f g : Rule} {e X s m l y z ξ : I} (a : Endpoint f g e X s m)
  (b : FlatLow f (lowerCut (flipOuter f))) (hl : edge g < σ l)

include a b hl
lemma main_refined :
    (∫ y in J g l, total g l y) + bandRate g l*(∫ y in J g l, dA g l y) ≤
      Strip.L g l*(anchor g l-height g l*gap g)+height g l*area f+
      first g l*dM g l+(endRate g l-u g)*dM g l := by
  have hg := a.flat.meas
  let c := anchor g l-height g l*gap g
  let I₀ := volume.restrict (J g l)
  have he : Integrable (fun y => height g l*exc g y) I₀ :=
    ((exc_int g).const_mul _).integrableOn
  have hn : Integrable (fun y => first g l*nA g l y) I₀ :=
    ((nA_bd hg l).int.const_mul _).integrableOn
  have hm : Integrable (fun y => (endRate g l-u g)*M g l y) I₀ :=
    ((M_bd hg l).int.const_mul _).integrableOn
  have hd : Integrable (fun y => bandRate g l*dA g l y) I₀ :=
    ((dA_bd hg l).int.const_mul _).integrableOn
  have hce : Integrable (fun y => c+height g l*exc g y) (volume.restrict (J g l)) :=
    (integrable_const _).add he
  have hcen : Integrable (fun y => c+height g l*exc g y+first g l*nA g l y) (volume.restrict (J g l)) :=
    hce.add hn
  have hh : (∫ y in J g l, total g l y+bandRate g l*dA g l y) ≤
      ∫ y in J g l, c+height g l*exc g y+first g l*nA g l y+(endRate g l-u g)*M g l y := by
    apply setIntegral_mono_on_ae ((total_bd hg l).int.integrableOn.add hd)
      (hcen.add hm) measurableSet_Ioo
    filter_upwards [local_refined a b hl] with y h h'
    simp only [Pi.add_apply,c]
    linarith only [h h']
  rw [integral_add (total_bd hg l).int.integrableOn hd,integral_const_mul,
    integral_add hcen hm,
    integral_add hce hn,integral_add (integrable_const _) he,
    setIntegral_const,smul_eq_mul,massIoo (core_le a hl),integral_const_mul,
    OneFlat.price_mass a b hl.le,integral_const_mul,integral_const_mul] at hh
  have hw : (∫ y in J g l, nA g l y) = dM g l := missing_col hg _
  rw [hw] at hh
  exact hh

lemma integrate_refined (hd : gap g ≤ height g l) :
    trace g l-baseline f g (σ l) ≤
      -u g*dM g l+first g l*dM g l+endRate g l*dM g l := by
  rw [total_eq a.flat.meas,domain,split_interval (total_bd a.flat.meas l).int
    a.term.sel.orient (core_le a hl)]
  have he : baseline f g (σ l) =
      (Strip.L g l+gap g)*anchor g l-height g l*(gap g*Strip.L g l-area f) := by
    unfold anchor Strip.L gap height baseline
    ring
  rw [he]
  linarith only [main_refined a b hl,band_combined a b hl hd]

lemma trace_refined (hd : gap g ≤ height g l)
    (hp : 0 < trace g l-baseline f g (σ l)) :
    trace g l-baseline f g (σ l) ≤
      -u g*α g l*β g l+firstPrice (gap g) (height g l) (cols g l) (α g l)*β g l+
      rows g l*max (β g l-height g l) 0*α g l :=
  corner (missing_nonneg a.flat.meas (core_le a hl)) (missing_bound a hl)
    (sub_nonneg.mpr (rows_cap _ (core_le a hl))) (sub_nonneg.mpr (cols_cap _ (core_le a hl)))
    (integrate_refined a b hl hd) hp

#print axioms trace_refined
end Colouring.Continuum.Large
