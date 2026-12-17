module

public import SharpEulerDefect
public import TreeEulerResponse

@[expose] public section


/-! R10. A missing original bit forces the residual incoming mass
at the preceding pair to reach the height. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Mark
open ZPlateau Strip Large Arms
open Collapse (Bounded)
open Hessian (W W_false W_true N D)
variable {f g h : Rule} {e X s m l i j x y : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)


def probe (g:Rule) (l i:I) := ∫ x in Arms.H g l (height g l + Large.gap g),defect g l (x,i)

lemma probe_bd (hg:Measurable g) (l:I) : Bounded (probe g l) :=
  rows_bd ((defect_bd hg l).comp measurable_swap) (H_meas ..)
lemma probe_nn (g:Rule) (l i:I) : 0 ≤ probe g l i := integral_nonneg fun _ => (defect_box ..).1
lemma probe_eq (hg:Measurable g) (l:I) :
    (∫ i in J g l \ Arms.H g l (β g l),probe g l i) =
      ∫ x in Arms.H g l (height g l+Large.gap g),R g l x := by
  apply integral_integral_swap (f:=fun i x => defect g l (x,i))
  rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  exact ((defect_bd hg l).comp measurable_swap).int.integrableOn

lemma incoming_nn (g h:Rule) (l:I) (v:Pair) : 0 ≤ incoming g h l v :=
  integral_nonneg fun _ => (bits_bounds _ _).1

include c
lemma interior_eq : ∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l →
    incoming g h l v = incoming g g l v := by
  filter_upwards [ae_before c.blocks.residual] with v hv hx hy
  apply setIntegral_congr_ae measurableSet_Ioo
  filter_upwards [hv] with z hz hw
  change bits h (z,v)=bits g (z,v)
  have hh : h (z,v)=g (z,v) := hz hw.2 hx.2 hy.2
  by_cases he : g (z,v)=true
  · exact (W_true (hh.trans he)).trans (W_true he).symm
  exact (W_false (fun h => he (hh.symm.trans h))).trans (W_false he).symm

include a b
lemma missing_defect : ∀ᵐ v:T,v.1∈J g l → v.2.1∈J g l → v.2.2∈J g l → h v≠true →
    defect g l (v.1,v.2.1)=1 := by
  have mp : MeasurePreserving (fun v:T => (v.1,v.2.1)) volume volume :=
    measurePreserving_fst.comp PairStep.outward_mp.symm
  have hd := c.blocks.out_flat a
  rw [OneFlat.end_cut a b] at hd
  filter_upwards [mp.quasiMeasurePreserving.ae (interior a b c),
    mp.quasiMeasurePreserving.ae (interior_eq c),
    measurePreserving_snd.quasiMeasurePreserving.ae hd,
    weak_bit c.blocks.meas c.blocks.opt] with v hn he hd hr hx hi hy hh
  have hu : 1 ≤ N h v.1 v.2.1 + D h v.2.1 v.2.2 := hr.2 hh
  have hv : D h v.2.1 v.2.2 ≤ 1 - t g := hd (a.term.sel.orient.trans_lt hy.1)
  have hn : N h v.1 v.2.1 = (l:ℝ)+incoming g g l (v.1,v.2.1) :=
    (hn hx hi).trans (congrArg ((l:ℝ)+·) (he hx hi))
  have hs : height g l ≤ incoming g g l (v.1,v.2.1) := by
    change 1-(l:ℝ)-(1-t g) ≤ _
    linarith only [hu,hv,hn]
  exact indicator_of_mem (show (v.1,v.2.1)∈{p:Pair|height g l ≤ incoming g g l p} from hs) _

lemma inside_faces :
    ∀ᵐ y:I,y∈J g l → ∀ᵐ i:I,i∈J g l →
      height g l*defect g l (i,y) ≤ incoming g h l (i,y) ∧
      height g l+Large.gap g-incoming g h l (i,y) ≤ probe g l i := by
  filter_upwards [ae_rev (interior_eq c),ae_rev (ae_before (missing_defect a b c))] with y he hd hy
  filter_upwards [he,hd] with i hi hd hx
  constructor
  · rw [hi hx hy]
    by_cases hw : height g l ≤ incoming g g l (i,y)
    · rw [defect,indicator_of_mem (show (i,y)∈{p:Pair|height g l ≤ incoming g g l p} from hw),
        Pi.one_apply,mul_one]
      exact hw
    rw [defect,indicator_of_notMem (show (i,y)∉{p:Pair|height g l ≤ incoming g g l p} from hw),mul_zero]
    exact incoming_nn .. 
  let S := Arms.H g l (height g l+Large.gap g)
  have hp := sub_pos.mpr (show t g<q g by rw [a.t_eq,a.q_eq];exact a.active.proj.less)
  have hS : volume.real S=height g l+Large.gap g :=
    H_mass (add_pos c.pos hp).le (c.right.le.trans (β_cap ..))
  have hw : Integrable (fun z=>W h z i y) volume :=
    ((Collapse.bbits c.blocks.meas).comp (measurable_id.prodMk measurable_const)).int
  have hh : Integrable (fun z=>defect g l (z,i)) volume :=
    ((defect_bd a.flat.meas l).comp (measurable_id.prodMk measurable_const)).int
  have hl : (∫ _ in S,(1:ℝ)) ≤ ∫ z in S,defect g l (z,i)+W h z i y := by
    refine setIntegral_mono_ae_restrict (integrable_const _) (hh.add hw).integrableOn ?_
    apply (ae_restrict_iff' (show MeasurableSet S from H_meas ..)).mpr
    filter_upwards [hd] with z hz hz'
    by_cases hp : h (z,i,y)=true
    · rw [W_true hp];exact le_add_of_nonneg_left (defect_box ..).1
    rw [W_false hp,hz hz'.1 hx hy hp,add_zero]
  have hr := setIntegral_mono_set hw.integrableOn
    (Eventually.of_forall fun _ => (bits_bounds h _).1) (Eventually.of_forall (H_J g l (height g l+Large.gap g)))
  rw [setIntegral_const,smul_eq_mul,hS,mul_one,integral_add hh.integrableOn hw.integrableOn] at hl
  exact sub_le_iff_le_add.mpr (hl.trans (add_le_add le_rfl hr))

#print axioms inside_faces
end Colouring.Continuum.Residual.Mark
