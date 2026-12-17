module

public import SharpSupportLow

@[expose] public section


/-! W04. A second shortProbe of length h pays the original trace
charge, including when a band section is positive. -/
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


def shortProbe (g:Rule) (l i:I) := ∫ x in Arms.H g l (height g l),defect g l (x,i)

lemma shortProbe_bd (hg:Measurable g) (l:I) : Bounded (shortProbe g l) :=
  rows_bd ((defect_bd hg l).comp measurable_swap) (H_meas ..)
lemma shortProbe_nn (g:Rule) (l i:I) : 0 ≤ shortProbe g l i := integral_nonneg fun _ => (defect_box ..).1
lemma shortProbe_eq (hg:Measurable g) (l:I) :
    (∫ i in J g l \ Arms.H g l (β g l),shortProbe g l i) =
      ∫ x in Arms.H g l (height g l),R g l x := by
  apply integral_integral_swap (f:=fun i x => defect g l (x,i))
  rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  exact ((defect_bd hg l).comp measurable_swap).int.integrableOn

include a c b
lemma top_faces :
    ∀ᵐ y:I,y∈J g l → ∀ᵐ i:I,i∈J g l →
      height g l*defect g l (i,y) ≤ incoming g h l (i,y) ∧
      height g l-incoming g h l (i,y) ≤ shortProbe g l i := by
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
  let S := Arms.H g l (height g l)
  have hp := gap_p a
  have hS : volume.real S=height g l :=
    H_mass c.pos.le ((show height g l ≤ β g l by linarith only [c.right,hp]).trans (β_cap ..))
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
    (Eventually.of_forall fun _ => (bits_bounds h _).1) (Eventually.of_forall (H_J g l (height g l)))
  rw [setIntegral_const,smul_eq_mul,hS,mul_one,integral_add hh.integrableOn hw.integrableOn] at hl
  exact sub_le_iff_le_add.mpr (hl.trans (add_le_add le_rfl hr))

lemma top_bound :
    ∀ᵐ v : Pair,v.1∈J g l →
      column g h l v ≤ (height g l)*β g l +
        (∫ x in Arms.H g l (height g l),R g l x) - height g l*w g l v.1+
          Large.gap g*incoming g h l v+2*(height g l+Large.gap g-incoming g h l v)*outX g h v := by
  have hg := a.flat.meas
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (top_faces a b c)] with v hv hy
  let S := Arms.H g l (β g l)
  have hs : MeasurableSet S := H_meas ..
  let k := height g l
  let F := fun i => (k-incoming g h l (i,v.1))*W h i v.1 v.2
  have hi : Integrable F volume :=
    (((Bounded.const _).sub ((incoming_bd g l c.blocks.meas).comp (measurable_id.prodMk measurable_const))).mul
      ((Collapse.bbits c.blocks.meas).comp (measurable_id.prodMk measurable_const))).int
  have hc : Integrable (fun i=>defect g l (i,v.1)) volume :=
    ((defect_bd hg l).comp (measurable_id.prodMk measurable_const)).int
  have hl : (∫ i in S,F i) ≤ ∫ i in S,k-height g l*defect g l (i,v.1) := by
    refine setIntegral_mono_ae_restrict hi.integrableOn
      ((integrable_const _).sub (hc.const_mul _)).integrableOn ?_
    apply (ae_restrict_iff' hs).mpr
    filter_upwards [hv hy] with i hh hx
    dsimp only [F]
    by_cases hw : h (i,v.1,v.2)=true
    · rw [W_true hw,mul_one]
      exact sub_le_sub_left (hh hx.1).1 _
    rw [W_false hw,mul_zero]
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (defect_box ..).2 c.pos.le).trans
      (by rw [mul_one]))
  have hr : (∫ i in J g l \ S,F i) ≤ ∫ i in J g l \ S,shortProbe g l i := by
    refine setIntegral_mono_ae_restrict hi.integrableOn (shortProbe_bd hg l).int.integrableOn ?_
    apply (ae_restrict_iff' (band_of_high g l)).mpr
    filter_upwards [hv hy] with i hh hx
    dsimp only [F]
    by_cases hw : h (i,v.1,v.2)=true
    · rw [W_true hw,mul_one]
      exact (hh hx.1).2
    rw [W_false hw,mul_zero]
    exact shortProbe_nn ..
  rw [integral_sub (integrable_const _) (hc.const_mul _).integrableOn,
    setIntegral_const,smul_eq_mul,show volume.real S=β g l from H_mass
      (β_pos a c).le (β_cap g l),integral_const_mul] at hl
  rw [setIntegral_sdiff hs hi.integrableOn (H_J ..),shortProbe_eq hg l] at hr

  have hh : (∫ i in J g l,F i) ≤ k*β g l +
      (∫ x in Arms.H g l k,R g l x) - height g l*(∫ i in S,defect g l (i,v.1)) := by
    linarith only [hl,hr]
  have hw : (∫ i in J g l,(height g l+Large.gap g-incoming g h l (i,v.1))*W h i v.1 v.2) =
      (∫ i in J g l,F i) + Large.gap g*incoming g h l v := by
    have hu : Integrable (fun i=>W h i v.1 v.2) volume :=
      ((Collapse.bbits c.blocks.meas).comp (measurable_id.prodMk measurable_const)).int
    change _ = _ + Large.gap g*(∫ i in J g l,W h i v.1 v.2)
    rw [← integral_const_mul,← integral_add hi.integrableOn (hu.const_mul _).integrableOn]
    refine setIntegral_congr_fun measurableSet_Ioo (fun i _ => ?_)
    dsimp only [F,k]
    ring
  rw [column,hw]
  dsimp only [k,S] at hh
  unfold w
  linarith only [hh]

#print axioms top_bound
end Colouring.Continuum.Residual.Mark
