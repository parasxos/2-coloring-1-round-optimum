module

public import TreeChildFree

@[expose] public section


/-! W03. The reflected residual window can be used without changing
the optimal value of either of the parent window counts. -/
open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large Hessian
variable {f g h : Rule} {e X s m l : I} {p : Blocks} {n : ℕ} {r : ℝ} {ρ : I → I}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n) (u : Phase g h l r) (d : Turn (H g l r) ρ)

include u d
lemma Phase.gates : Gates (H g l r) (rightSet g l) (leftSet g l) ρ :=
  ⟨d,H_meas _ _ _,H_meas _ _ _,u.sa,u.sb⟩

abbrev converted (g h : Rule) (l : I) (ρ : I → I) : Rule := h ∘ switch (rightSet g l) ρ

include a b c
theorem free_of_phase : ∀ᵐ v:T, Free (rightSet g l) (leftSet g l) ρ h v := by
  have x : MeasurePreserving (fun v:T => (ρ v.1,v.2.1,v.2.2)) volume volume :=
    d.mp.prod (MeasurePreserving.id volume)
  have i : MeasurePreserving (fun v:T => (v.1,ρ v.2.1,v.2.2)) volume volume :=
    (MeasurePreserving.id volume).prod (d.mp.prod (MeasurePreserving.id volume))
  have y : MeasurePreserving (fun v:T => (v.1,v.2.1,ρ v.2.2)) volume volume :=
    (MeasurePreserving.id volume).prod ((MeasurePreserving.id volume).prod d.mp)
  have ht := trace_table a b c u
  filter_upwards [ht,x.quasiMeasurePreserving.ae ht,i.quasiMeasurePreserving.ae ht,
    y.quasiMeasurePreserving.ae ht] with v hv hx hi hy
  refine ⟨?_,?_,?_⟩
  · intro hm
    by_cases hz : v.1∈H g l r
    · exact Bool.eq_iff_iff.mpr (not_iff_not.mp
        ((hx.left ((d.stable _).mpr hz) hm).trans (hv.left hz hm).symm))
    rw [d.fix _ hz]
  · intro hx' hy'
    by_cases hz : v.2.1∈H g l r
    · exact Bool.eq_iff_iff.mpr
        ((hi.mid hx' ((d.stable _).mpr hz) hy').trans (hv.mid hx' hz hy').symm)
    rw [d.fix _ hz]
  intro hm
  by_cases hz : v.2.2∈H g l r
  · exact Bool.eq_iff_iff.mpr (not_iff_not.mp
      ((hy.right hm ((d.stable _).mpr hz)).trans (hv.right hm hz).symm))
  rw [d.fix _ hz]

theorem converted_best :
    Measurable (converted g h l ρ) ∧ Tree.Best 1 (event (converted g h l ρ)) :=
  ⟨c.blocks.meas.comp (u.gates d).switch_pres.measurable,
    (u.gates d).best c.blocks.meas (Split.best c.blocks.meas c.blocks.opt) (free_of_phase a b c u d)⟩

#print axioms converted_best
end Colouring.Continuum.Residual.Arms
