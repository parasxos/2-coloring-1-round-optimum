module

public import SharpLargeRows

@[expose] public section


/-! A14. Full rows of the central trace persist through the extra band.
Charging that band at the remaining row length permits the same argument
for gaps all the way down to zero. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip

variable {f g : Rule} {e X s m l y z ξ : I} (a : Endpoint f g e X s m)
  (b : FlatLow f (lowerCut (flipOuter f))) (hl : edge g < σ l)

def bandRate (g : Rule) (l : I) := max (u g - rows g l) 0

include a hl
lemma prior_length (hx : ξ∈Strip.band g) : nA g l ξ ≤ α g l := by
  obtain ⟨y,hy,hy'⟩ := exists_between ((left_core a.term.sel).trans hl)
  refine (sub_le_sub_left ?_ _).trans (nA_le a (y:=y) ⟨hy,hy'⟩)
  have hg := central_bd a.flat.meas l
  refine setIntegral_mono_on ((hg.comp (measurable_id.prodMk measurable_const)).int.integrableOn)
    ((hg.comp (measurable_id.prodMk measurable_const)).int.integrableOn) measurableSet_Ioo ?_
  intro x _
  by_cases he : threshold g (x,y) < σ l
  · have hh := lt_of_le_of_lt (threshold_mono a.flat.alt
      (show (x,ξ) ≤ (x,y) from ⟨le_rfl,(hx.2.trans hy).le⟩)) he
    simp [centralTrace,he,hh]
  simpa only [centralTrace,indicator_of_notMem
    (show (x,y) ∉ {p | threshold g p < σ l} from he),id_eq]
      using (ind_box {p | threshold g p < σ l} (x,ξ)).1

include b
lemma band_refined (hd : gap g ≤ height g l) : ∀ᵐ ξ:I, ξ ∈ Strip.band g →
    total g l ξ ≤ anchor g l + bandRate g l*nA g l ξ := by
  filter_upwards [prior_pin a hl] with ξ hξ hx
  have hi : ri g l ξ ≤ gap g := by
    have hz : row (lowerCut g) (σ l) (incomingTrace g l) ξ = 0 := hξ hx
    simpa only [hz,add_zero] using ri_bound a hl ξ
  rw [base_total,rr_band a b hl hx,cc_eq a b hl (hx.2.trans ((left_core a.term.sel).trans hl)),
    ck_band a b hl hx,anchor,mul_zero]
  have hw : (nA g l ξ-height g l)*ri g l ξ ≤ bandRate g l*nA g l ξ := by
    rcases le_total (nA g l ξ) (height g l) with ht|ht
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (ri_nn g l ξ)).trans
        (mul_nonneg (le_max_right _ _) (nA_nn a hl ξ))
    have hc := prior_length a hl hx
    rw [α,height_id] at hc
    exact mul_le_mul (le_trans (by linarith only [hc]) (le_max_left _ _))
      (hi.trans (hd.trans ht)) (ri_nn g l ξ) (le_max_right _ _)
  rw [gap_id,height_id]
  linarith only [Fwd_cost g l ξ,Bwd_cost g l ξ,hw]

lemma band_combined (hd : gap g ≤ height g l) :
    (∫ ξ in Strip.band g, total g l ξ) ≤ gap g * anchor g l +
      bandRate g l*(∫ y in J g l, dA g l y) := by
  have hg := a.flat.meas
  have he : (∫ ξ in Strip.band g, total g l ξ) ≤
      ∫ ξ in Strip.band g, anchor g l + bandRate g l*nA g l ξ :=
    setIntegral_mono_on_ae (total_bd hg l).int.integrableOn
      ((integrable_const _).add ((nA_bd hg l).int.const_mul _).integrableOn)
      measurableSet_Ioo (band_refined a b hl hd)
  rw [integral_add (integrable_const _) ((nA_bd hg l).int.const_mul _).integrableOn,
    setIntegral_const,smul_eq_mul,band_mass a.term.sel,integral_const_mul,dA_mass a hl] at he
  exact he

#print axioms band_combined
end Colouring.Continuum.Large
