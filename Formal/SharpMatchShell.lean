module

public import SharpMatchPrice

@[expose] public section


/-! K05 and K09. Subtract the complementary price, primitive and
terminal cube bound with the same low decision table in both cases. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip
variable {k:Rule} {r:I}

def net (m k K D F A κ:ℝ) :=
  m-Localize.Match.base k K-K^4/24-κ*(K+D)^4/8+K*D^3/24+F*K*D^2/4+A*F^2/2

lemma net_scaled (s m k K D F A κ:ℝ) :
    net (s^4*m) (s*k) (s*K) (s*D) (s*F) (s^2*A) κ = s^4*net m k K D F A κ := by
  unfold net Localize.Match.base
  ring

lemma price_at_open (f:Rule) (w:I) (τ:ℝ) :
    priceAt f (Ioi w) τ = priceAt f (Ioo w 1) τ := by
  have he : Ioi w =ᵐ[volume] Ioo w 1 := by
    filter_upwards [volume.ae_ne (1:I)] with x hx
    exact ⟨fun h=>⟨h,lt_of_le_of_ne x.2.2 hx⟩,fun h=>h.1⟩
  have hp : Ioi w ×ˢ Ioi w =ᵐ[volume] Ioo w 1 ×ˢ Ioo w 1 := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae he,
      measurePreserving_snd.quasiMeasurePreserving.ae he] with p hx hy
    exact and_congr hx hy
  rw [priceAt,priceAt,Measure.restrict_congr_set hp]
  exact integral_congr_ae (Eventually.of_forall fun p=>by
    simp only [box,Mark.prev,Mark.nextW,Measure.restrict_congr_set he])

theorem AtPrice.net_le {Y:ℝ} (h:AtPrice k r Y) (d:Pins k r) :
    net (priceAt k (Ioi r) (1-(r:ℝ))) (1-(r:ℝ)) (coreK k r) (coreD k)
      (coreF k r) (WeightedLayer.total k) Sharp.κ₀ ≤ Y := by
  have he:=d.first_complement
  dsimp only at he
  rw [price_at_open (rev k),show 1-t k-(t k-r)=1+(r:ℝ)-2*t k by ring] at he
  rw [he]
  unfold AtPrice at h
  refine le_trans (le_of_eq ?_) (sub_le_iff_le_add'.mpr h)
  dsimp only [net,Localize.Match.base,prim,coreD,coreF,coreK]
  ring

#print axioms AtPrice.net_le
end Colouring.Continuum.Residual.Arms.Step
