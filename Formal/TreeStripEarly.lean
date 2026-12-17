module

public import StripPrefix

@[expose] public section


/-! A09. A pure prefix reaches each ordered point above its lower edge. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian

variable {f g h : Rule} {e X s m l β : I} {p : Blocks}

namespace Prefix

theorem earlier (b : Prefix f g h l p) (_a : Endpoint f g e X s m) :
    ∀ᵐ v : T, lowerCut g < v.1 → lowerCut g < v.2.1 → v.2.1 < v.2.2 → σ l < v.2.2 → h v = true := by
  filter_upwards [b.cube,measurePreserving_snd.quasiMeasurePreserving.ae
    (measurePreserving_fst.quasiMeasurePreserving.ae b.blocks.interior)] with v hc hi hx hy hz ht
  by_contra hn
  obtain ⟨hl,_,hw⟩ := (hc hx hy (hy.trans hz) (.inr (.inr ht))).mp hn
  exact hz.not_ge (hw.trans (hi hl).2.1).le

theorem triangle (b : Prefix f g h l p) (a : Endpoint f g e X s m) (hl : spikeTarget f ≤ (l:ℝ)) :
    SpikeTriangle g h (spikeTarget f) := by
  filter_upwards [b.earlier a] with v hv hx hy hz ht
  exact hv (show q g < (v.1:ℝ) from by linarith only [hx]) hy hz
    (show 1-(l:ℝ) < (v.2.2:ℝ) from by linarith only [ht,hl])

#print axioms triangle
end Prefix
end Colouring.Continuum.Strip
