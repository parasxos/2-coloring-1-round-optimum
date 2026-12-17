module

public import StrictShellSample
public import SharpStripLayer

@[expose] public section


/-! A07. The graph of the limiting cutoff has measure zero, even when the column weight has atoms. -/
open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}


namespace ShellLimit
variable {w : I → ℝ} {W : ℕ → I → ℝ}

lemma off_graph (hw : Bounded w) :
    ∀ᵐ v:Pair, 1-(v.1:ℝ) ≠ t g-μ g v.2+w v.2 := by
  have mp : MeasurePreserving (Prod.swap:Pair→Pair) volume volume :=
    Measure.measurePreserving_swap
  apply mp.quasiMeasurePreserving.ae (p:=fun v => 1-(v.2:ℝ) ≠ t g-μ g v.1+w v.1)
  have he : MeasurableSet {v:Pair | 1-(v.2:ℝ) = t g-μ g v.1+w v.1} :=
    measurableSet_eq_fun (measurable_const.sub measurable_snd.subtype_val)
      ((measurable_const.sub ((exc_bd (flipOuter g)).meas.comp measurable_fst)).add
        (hw.meas.comp measurable_fst))
  rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae
    (p:=fun v:Pair => 1-(v.2:ℝ) ≠ t g-μ g v.1+w v.1) he.compl]
  filter_upwards with ξ
  by_cases hh : ∃ z:I, 1-(z:ℝ)=t g-μ g ξ+w ξ
  · obtain ⟨z,hz⟩ := hh
    filter_upwards [volume.ae_ne z] with y hy he
    exact hy (Subtype.ext (show (y:ℝ)=z by linarith only [show 1-(y:ℝ)=t g-μ g ξ+w ξ from he,hz]))
  exact Eventually.of_forall fun z hz => hh ⟨z,hz⟩

lemma Conv.C_limit (c : Conv (band g) W w) (hw : Bounded w) (l : I) :
    Conv (J g l) (fun n => C g (W n)) (C g w) := by
  have he : Conv (J g l ×ˢ band g) (fun n => Function.uncurry (cutoff g (W n)))
      (Function.uncurry (cutoff g w)) := by
    refine ⟨fun n => cutoff_bd g (c.bd n),
      ⟨1,fun n x => (abs_of_nonneg (ind_box _ _).1).trans_le (ind_box _ _).2⟩,?_⟩
    filter_upwards [off_graph (g:=g) hw,
      measurePreserving_snd.quasiMeasurePreserving.ae c.lim] with v hv he' h
    have ht : Tendsto (fun n => t g-μ g v.2+W n v.2) atTop (𝓝 (t g-μ g v.2+w v.2)) :=
      tendsto_const_nhds.add (he' h.2)
    apply tendsto_nhds_of_eventually_eq
    rcases lt_or_gt_of_ne hv with h'|h'
    · filter_upwards [ht.eventually (lt_mem_nhds h')] with n hn
      simp [Function.uncurry,cutoff,h',show 1-(v.1:ℝ)<t g-μ g v.2+W n v.2 from hn]
    filter_upwards [ht.eventually (gt_mem_nhds h')] with n hn
    simp [Function.uncurry,cutoff,h'.not_gt,
      (show t g-μ g v.2+W n v.2<1-(v.1:ℝ) from hn).not_gt]
  exact he.row

lemma Conv.last_limit (c : Conv (band g) W w) (hw : Bounded w) (l : I) :
    Conv (J g l) (fun n => last g (W n)) (last g w) :=
  ((Conv.const (J g l) (1-2*q g)).add (Conv.fixed _ (exc_bd g))).add (c.C_limit hw l)

lemma mid_bd (g : Rule) : Bounded (mid g) :=
  (Bounded.const _).add (C_bd g (Bounded.const 0))

#print axioms Conv.last_limit
end ShellLimit

end Colouring.Continuum.Strip
