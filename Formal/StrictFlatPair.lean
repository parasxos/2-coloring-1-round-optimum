module

public import StrictFlatDepth
public import StrictFlatUpper

@[expose] public section


/-! A14. Endpoint inequality (27) for a surviving active pair. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.OneFlat
open ZPlateau Hessian Strip ResetData
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (c : Prefix f g h l p)


open Removal
include a b c
theorem active_pair (hq : 2*q g≤1) (ha : 0<area f) :
    ∃ Y : ℝ, t g<Y ∧ Y≤1-q g ∧
      (l:ℝ)*Y-(l:ℝ)^2/2+(l:ℝ)*bCut f/2 ≤ q g*(Y-t g)+max (Y-q g) 0 ^2/4 := by
  let S := traceStrip g (lowerCut g)
  have he : volume.real S = area f := (strip_area a.flat.meas a.flat.alt a.flat.opt).trans a.area_left
  have hn : volume S ≠ 0 := by
    intro h
    have h₀ : volume.real S = 0 := by rw [measureReal_def,h];simp
    exact ha.ne' (he.symm.trans h₀)
  have hv := (active_degree a b).and ((active_upper a b c).and
    ((Intermediate.active_cap a.term.sel (w:=lowerCut g) hq).and
    (c.toSpikeReset.sections.and (measurePreserving_snd.quasiMeasurePreserving.ae (prefix_cost a c)))))
  obtain ⟨v,hv',hd,hu,hc,hs,hp⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hn (ae_restrict_of_ae hv)
  obtain ⟨hx,hy⟩ := hd hv'
  have hw : D g v.1 v.2 ≤ 1 - q g := hc hv'
  refine ⟨D g v.1 v.2,hy,hw,le_trans ?_ (hu hv')⟩
  have ht := hv'.2.1
  have hoe := (hs hx.1 hx.2 ht).1
  let w := outDeg g v
  have hl : l≤w := (c.flat.trans (end_cut a b).le).trans (show t g≤D g v.1 v.2 from hy.le)
  have hq' : lowerCut g ≤ σ w := by
    change q g ≤ 1 - D g v.1 v.2
    linarith only [hw]
  refine (hp ht w hl hq').trans ?_
  let G := fun z => W h v.1 v.2 z * D h v.2 z
  have hg : Integrable G volume := (((Collapse.bbits c.meas).comp
    (show Measurable (fun z : I => (v.1,v.2,z)) by fun_prop)).mul
    ((D_bd c.meas).comp (show Measurable (fun z : I => (v.2,z)) by fun_prop))).int
  refine le_trans ?_ (setIntegral_le_integral (s:=Ioo (σ w) 1) hg (Eventually.of_forall
    fun _ => mul_nonneg (bits_bounds _ _).1 (outDeg _ _).2.1))
  refine le_of_eq (setIntegral_congr_ae measurableSet_Ioo ?_)
  filter_upwards [hoe] with z hz hz'
  have hb : h (v.1,v.2,z) = true := hz.trans (bit_of_out_tail a.flat.alt (w:=z) hz'.1)
  rw [W_one hb,one_mul]

#print axioms active_pair

end Colouring.Continuum.OneFlat
