module

public import StripRect
public import SharpStripMarker

@[expose] public section


/-! A07. A lower bound on the loss from inserting a singleton at the
inner edge of the prefix, obtained by changing the three actions in order. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
open Collapse (Bounded bbits)
variable {f g h : Rule} {e X s m l i y z : I} {p : Blocks}

namespace Marker
variable (a : Marker)

theorem cost_bound (c : Endpoint f g e X s m) (b : Prefix f g h l p)
    (d : a.Ready g l) :
    a.value h-(a.single g l).value h ≤ a.bill f g l := by
  have ir := a.rb b.meas
  have ic := a.cb g l
  have il := a.lb b.meas g l
  have ir₁ := col_bd ir (lowerCut g) (σ l)
  have ic₁ := row_bd ic (lowerCut (flipOuter g)) (lowerCut g)
  have ic₂ := col_bd ic (lowerCut g) (σ l)
  have il₁ := row_bd il (lowerCut g) (σ l)
  have il₂ := row_bd il (lowerCut (flipOuter g)) (lowerCut g)
  have hk : (∫ v in J g l ×ˢ J g l, a.rCost h v)+(∫ v in J g l ×ˢ band g, a.cCost g l v)
      ≤ a.kGain g l := by
    have hu : Bounded (fun v : Pair => a.K₀ (v.2,v.1)*
        (last g (a.w g) v.2-row (lowerCut g) (σ l) a.O v.1)) :=
      (a.Kb.comp measurable_swap).mul (((last_bd g (a.wb g)).comp measurable_snd).sub
        ((row_bd a.Ob _ _).comp measurable_fst))
    rw [rect_second ir,rect_first ic]
    erw [← integral_add ir₁.int.integrableOn ic₁.int.integrableOn]
    exact setIntegral_mono_on_ae (ir₁.add ic₁).int.integrableOn
      (row_bd hu _ _).int.integrableOn (jm g l) (a.k_part c b d)
  have hi : (∫ v in J g l ×ˢ J g l, a.cCost g l v)+(∫ v in J g l ×ˢ J g l, a.lCost g h l v)+
        (∫ v in J g l ×ˢ band g, a.lCost g h l v) ≤ a.iGain g l-a.oLoss g l := by
    have hu : Bounded (fun v : Pair => a.I₀ v*(u g-col (lowerCut g) (σ l) a.O v.1)) :=
      a.Ib.mul ((Bounded.const _).sub ((col_bd a.Ob _ _).comp measurable_fst))
    have hv : Bounded (fun v : Pair => a.center v*mid g v.1) :=
      a.bc.bd.mul ((mid_bd g).comp measurable_fst)
    have hw : a.oLoss g l = ∫ y in J g l, a.oPart g l y :=
      (rect_first hv _ _).symm.trans (rect_second hv _ _)
    have iI : Bounded (a.iPart g l) := row_bd hu _ _
    have iO : Bounded (a.oPart g l) := col_bd hv _ _
    rw [rect_second ic,rect_first il,rect_first il,hw]
    erw [← integral_add ic₂.int.integrableOn il₁.int.integrableOn,
      ← integral_add (ic₂.add il₁).int.integrableOn il₂.int.integrableOn,
      ← integral_sub iI.int.integrableOn iO.int.integrableOn]
    exact setIntegral_mono_on_ae ((ic₂.add il₁).add il₂).int.integrableOn
      (iI.sub iO).int.integrableOn (jm g l) (a.i_part c b d)
  obtain ⟨hl,hh⟩ := a.band_rest c b d
  rw [a.raw b.meas,bill]
  linarith only [hk,hi,hl,hh]

#print axioms cost_bound
end Marker
end Colouring.Continuum.Strip
