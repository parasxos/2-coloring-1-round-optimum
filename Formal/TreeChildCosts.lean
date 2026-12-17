module

public import TreeChildExterior

@[expose] public section


/-! W02 and W03. The two missing borders price all incoming and
outgoing sections, without taking a limit at a boundary point. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large Hessian
variable {f g h : Rule} {e X s m l i x y : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

lemma mid_cover (ha : Alternating g) (hi : i<σ l) :
    1-bits g (x,i,y) ≤ centralTrace g l (x,y) := by
  by_cases hw : threshold g (x,y) < σ l
  · rw [centralTrace,indicator_of_mem (show (x,y)∈{p | threshold g p<σ l} from hw),Pi.one_apply]
    exact sub_le_self _ (bits_bounds g _).1
  change 1-W g x i y ≤ _
  rw [W_true (bit_of_lt ha (hi.trans_le (le_of_not_gt hw))),sub_self]
  exact (ind_box _ _).1

include a b c
theorem costs : ∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l →
    (l:ℝ)+nA g l v.2 ≤ N h v.1 v.2 ∧ (l:ℝ)+M g l v.1 ≤ D h v.1 v.2 := by
  filter_upwards [pair_data a b c] with v hv hx hy
  have he : inMiss g l v.1 v.2 ≤ col (lowerCut g) (σ l) (centralTrace g l) v.2 :=
    integral_mono ((Collapse.Bounded.const 1).sub ((Collapse.bbits a.flat.meas).comp
      (measurable_id.prodMk measurable_const))).int.integrableOn
      ((central_bd a.flat.meas l).comp (measurable_id.prodMk measurable_const)).int.integrableOn
      (fun z => mid_cover a.flat.alt hx.2)
  have he' : outMiss g l v.1 v.2 ≤ row (lowerCut g) (σ l) (centralTrace g l) v.1 :=
    integral_mono ((Collapse.Bounded.const 1).sub ((Collapse.bbits a.flat.meas).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).int.integrableOn
      ((central_bd a.flat.meas l).comp (measurable_const.prodMk measurable_id)).int.integrableOn
      (fun z => mid_cover a.flat.alt hy.2)
  have hu : Strip.L g l=1-(l:ℝ)-q g := rfl
  unfold nA M
  rw [hu]
  constructor <;> linarith only [he,he',(hv hx hy).inc_eq,(hv hx hy).out_lower]

theorem border_costs
    (hl : ∀ᵐ y:I, y∈H g l (β g l) → height g l+Large.gap g<nA g l y)
    (hr : ∀ᵐ x:I, x∈H g l (α g l) → height g l+Large.gap g<M g l x) :
    ∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l →
      (v.2∈H g l (β g l) → q g < N h v.1 v.2) ∧
      (v.1∈H g l (α g l) → q g < D h v.1 v.2) := by
  filter_upwards [costs a b c,measurePreserving_snd.quasiMeasurePreserving.ae hl,
    measurePreserving_fst.quasiMeasurePreserving.ae hr] with v hv hl hr hx hy
  exact ⟨fun h => by linarith only [Mark.height_gap g l,hl h,(hv hx hy).1],
    fun h => by linarith only [Mark.height_gap g l,hr h,(hv hx hy).2]⟩

#print axioms border_costs
end Colouring.Continuum.Residual.Arms
