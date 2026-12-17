module

public import SharpStripMass
public import SharpStripHigh
public import TreeTerminalTie

@[expose] public section


/-! A07. At an unchanged high pair, the excess of the incoming
degree above the entire high interval is paid by the upper trace.
At a clean first input this excess is at most the gap. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian

variable {f g h : Rule} {e X s m l z : I} {p : Blocks}

lemma price_small (a : Endpoint f g e X s m) (hz : q g+rm f<(z:ℝ)) :
    exc g z ≤ q g-t g := by
  have he : {x | x<lowerCut g ∧ z<upperTrace g x} ≤ᵐ[volume]
      Ioo (lowerCut (flipOuter g)) (lowerCut g) := by
    filter_upwards [a.trace,volume.ae_ne (lowerCut (flipOuter g))] with x hx hn hh
    refine ⟨lt_of_le_of_ne (le_of_not_gt fun h' => ?_) hn.symm,hh.1⟩
    rw [a.right] at h'
    have h₁ : (z:ℝ)<upperTrace f x := hh.2.trans_eq hx
    have h₂ : (upperTrace f x:ℝ)-q f ≤ rm f := R_upper f h'
    linarith only [hz,h₁,h₂,a.q_eq]
  exact (len_ae he).trans_eq (massIoo a.term.sel.orient)

lemma price_total (a : Endpoint f g e X s m) (l : I) :
    (∫ z in Ioo (lowerCut g) (σ l), exc g z) ≤ area f := by
  rw [← a.area_left,← all_exc a.flat.meas a.flat.alt a.flat.opt]
  exact setIntegral_mono_set (exc_int _).integrableOn
    (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun _ hi => ⟨hi.1,hi.2.trans_le (σ l).2.2⟩)

theorem Prefix.price (b : Prefix f g h l p) (a : Endpoint f g e X s m) :
    ∀ᵐ z : Pair, z.2<1 → N h z.1 z.2 ≤ 1-q g+exc g z.1 := by
  have mp : MeasurePreserving (Prod.swap : Pair × I → T) volume volume :=
    Measure.measurePreserving_swap
  have me : MeasurePreserving (fun x : T => (x.1,x.2.1)) volume volume :=
    measurePreserving_fst.comp volume_preserving_prodAssoc.symm
  have he := mp.quasiMeasurePreserving.ae (b.idle.and
    (me.quasiMeasurePreserving.ae (Terminal.graph_null (upperTrace_mono a.flat.alt).measurable)))
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he] with z hz hl
  have hh : {x | h (x,z.1,z.2) = true} ≤ᵐ[volume]
      Ici (lowerCut g) ∪ {x | x<lowerCut g ∧ z.1<upperTrace g x} := by
    filter_upwards [hz] with x hx hv
    rcases le_or_gt (lowerCut g) x with h'|h'
    · exact Or.inl h'
    have hr : h (x,z.1,z.2) = g (x,z.1,z.2) :=
      hx.1 (Or.inl (fun h => h'.not_ge h.1.le))
    have hg : g (x,z.1,z.2) = true := hr.symm.trans hv
    exact Or.inr ⟨h',lt_of_le_of_ne
      ((threshold_of_bit a.flat.alt hg).trans (threshold_le_upperTrace _ _ hl)) hx.2⟩
  have hh' := (len_ae hh).trans (measureReal_union_le _ _)
  rw [measureReal_def volume (Ici _),unitInterval.volume_Ici,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (lowerCut g).2.2)] at hh'
  exact hh'

lemma area_price (a : Endpoint f g e X s m) : area f/u g < 0.022 := by
  have hu : u g=u f := by rw [u,u,a.q_eq,a.t_eq]
  rw [hu]
  linarith only [a.area_cap,a.trim.2.1,a.active.bpos]

#print axioms Prefix.price
#print axioms price_small
end Colouring.Continuum.Strip
