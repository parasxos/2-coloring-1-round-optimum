module

public import StrictFlatLayer
public import StrictLargeTotal
public import TreeSpikeFinish
public import ActivePair

@[expose] public section


/-! A14. An active pair has strict outgoing mass above the lower cut and the ordered price cap survives every reset. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.OneFlat
open ZPlateau Hessian Strip ResetData
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (c : Prefix f g h l p)


open Removal

include a b
lemma active_degree : ∀ᵐ v:Pair, v∈traceStrip g (lowerCut g) →
    v.1∈Strip.band g ∧ t g < D g v.1 v.2 := by
  let h₀ := flat a b
  let h₁ := a.term.sel
  have mp : MeasurePreserving (Prod.fst : Pair → I) volume volume := measurePreserving_fst
  filter_upwards [mp.quasiMeasurePreserving.ae h₀.flat,
    mp.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g)),
    mp.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut (flipOuter g))),
    prior_response h₀.opt h₀.meas,ae_before (left_pin a b),
    ae_before (endpoint_ties h₀.meas h₀.alt h₁.best)] with v hv hq ht hp he hr hs
  have hx := lt_of_le_of_ne hs.1 hq
  have hx' : lowerCut (flipOuter g)<v.1 := lt_of_le_of_ne (le_of_not_gt fun h =>
    hs.2.1.not_ge (hs.2.2.trans_eq (hv h))) ht.symm
  obtain ⟨i,_,hi,hi₀,hi₁,hi₂,hi₃⟩ :=
    choose_rank h₀.pos (hp.and (he.and (hr.and (h₀.in_cap hx))))
  have hn : g (i,v) ≠ true := fun h => ((hi₁ hi).mp h).not_ge hs.2.2
  have hw : 1 ≤ N g i v.1 + D g v.1 v.2 := le_of_not_gt fun h => hn (hi₀.mpr h)
  have hc : N g i v.1 ≤ 1 - t g := hi₃
  refine ⟨⟨hx',hx⟩,lt_of_le_of_ne (by linarith only [hw,hc]) ?_⟩
  intro hd
  have hu : N g i v.1 + D g v.1 v.2 = 1 := by linarith only [hw,hc,hd]
  have hj : D g v.1 v.2 = 0 ∨ D g v.1 v.2 = 1 := (hi₂ hu).imp And.right And.right
  rcases hj with hj|hj
  · exact (tpos h₁).ne' (hd.trans hj)
  have hh : q g + t g < 1 := h₀.gap
  linarith only [hd,hj,hh,qpos h₁]

include c
lemma active_caps : ∀ᵐ v:Pair, v.1∈Strip.band g → lowerCut g<v.2 →
    ∀ᵐ z:I, N h z v.1 ≤ 1-t g ∧ (lowerCut g<z → N h z v.1 ≤ N h v.1 v.2) := by
  have mp : MeasurePreserving (Prod.fst : Pair → I) volume volume := measurePreserving_fst
  have he := c.low
  rw [end_cut a b] at he
  filter_upwards [ae_before c.cross,ae_before c.inc,
    mp.quasiMeasurePreserving.ae (ae_rev (ae_before he)),
    mp.quasiMeasurePreserving.ae (ae_rev (ae_before c.idle)),
    mp.quasiMeasurePreserving.ae (ae_rev (ae_before c.wing))]
    with v hc hi hl hd hw hx hy
  have hq : lowerCut g<σ l :=
    (left_core a.term.sel).trans_le (unitInterval.symm_le_symm.mpr (c.flat.trans (end_cut a b).le))
  filter_upwards [hl,hd,hw,volume.ae_ne (0:I)] with z hz hz' hz'' hn
  have hz₀ : (0:I)<z := lt_of_le_of_ne z.2.1 hn.symm
  constructor
  · apply omitted_cost hz₀
    filter_upwards [hz] with y he hyl
    rw [he hyl hx.2,(flat a b).low_bit hyl hz₀ hx.2]
    decide
  intro hqz
  apply len_ae (show inc h z v.1 ≤ᵐ[volume] inc h v.1 v.2 from ?_)
  filter_upwards [hc,hi,hz',hz'',volume.ae_ne (σ l)] with y h₁ h₂ h₃ h₄ hn hv
  rcases lt_or_gt_of_ne hn with hl|hl
  · change h (y,v.1,v.2)=true
    rw [h₂ hx.1 hx.2 hy]
    by_cases hf : fixed (lowerCut g) l y z v.1
    · have h₅ : g (y,z,v.1) = true := (h₃ (.inl hf)).symm.trans hv
      exact Bool.le_iff_imp.mp (a.flat.alt le_rfl (hx.2.trans hqz).le (hx.2.trans hy).le) h₅
    have hu := not_not.mp (show ¬¬ (lowerCut g<y ∧ lowerCut g<z ∧
      (σ l<y ∨ σ l<z ∨ σ l<v.1)) from hf)
    have h₅ := (hu.2.2.resolve_left hl.not_gt).resolve_right (hx.2.trans hq).not_gt
    exact (hl.not_gt ((h₄ hu.1 hqz hx.1 hx.2 (.inr h₅)).mp hv).1).elim
  exact h₁ hl hx.1 hx.2 (a.term.sel.orient.trans_lt hy)

#print axioms active_degree
#print axioms active_caps

end Colouring.Continuum.OneFlat
