module

public import SharpEulerFaces

@[expose] public section


/-! R10. A high column with no outgoing band mass retains the
integrated defect. A positive band mass instead uses response. -/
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


lemma positive_scalar {U v h z β w:ℝ} (hu:0≤U) (hv:v≤z) (hi:U≤h+z)
    (hh:h+z≤β) (hd:2*z≤β) (hp:0<β) (hw:0≤w) (hm:w≤β) :
    (h+z)*U+2*(h+z-U)*v ≤ (h+z)*β-Euler.rawEll z h β*w := by
  let c := h+z
  let k := max c (2*z)
  have he : c*U+2*(c-U)*v ≤ c*k := by
    have hu' : c ≤ k := le_max_left ..
    have hv' : 2*v ≤ k := (mul_le_mul_of_nonneg_left hv (by norm_num)).trans (le_max_right ..)
    linarith only [mul_le_mul_of_nonneg_right hu' hu,
      mul_le_mul_of_nonneg_left hv' (show 0≤c-U from sub_nonneg.mpr hi)]
  have hh' : k ≤ β := max_le hh hd
  have hn : 0 ≤ c*(1-k/β) :=
    mul_nonneg (hu.trans hi) (sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa using hh')))
  have hb : Euler.rawEll z h β*w ≤ c*(1-k/β)*β :=
    mul_le_mul (min_le_right ..) hm hw hn
  rw [show c*(1-k/β)*β=c*β-c*k by field_simp] at hb
  exact he.trans (le_sub_iff_add_le.mpr (by linarith only [hb]))

lemma term_int (g:Rule) (l:I) (hh:Measurable h) (v:Pair) :
    Integrable (fun i => (height g l+Large.gap g-incoming g h l (i,v.1))*W h i v.1 v.2) volume :=
  (((Bounded.const _).sub ((incoming_bd g l hh).comp (measurable_id.prodMk measurable_const))).mul
    ((Collapse.bbits hh).comp (measurable_id.prodMk measurable_const))).int

lemma column_pos (g:Rule) (l:I) (hh:Measurable h) (v:Pair) :
    column g h l v ≤ (height g l+Large.gap g)*incoming g h l v +
      2*(height g l+Large.gap g-incoming g h l v)*outX g h v := by
  unfold column
  refine add_le_add ?_ le_rfl
  change _ ≤ (height g l+Large.gap g)*(∫ i in J g l,W h i v.1 v.2)
  rw [←integral_const_mul]
  refine setIntegral_mono_on (term_int g l hh v).integrableOn
    (((Collapse.bbits hh).comp (measurable_id.prodMk measurable_const)).int.const_mul _).integrableOn
      measurableSet_Ioo ?_
  intro i _
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (incoming_nn ..)) (bits_bounds _ _).1

include a
lemma gap_p : 0 < Large.gap g := by
  exact sub_pos.mpr (show t g<q g by rw [a.t_eq,a.q_eq];exact a.active.proj.less)

include c
lemma width_p : 0 < height g l+Large.gap g := add_pos c.pos (gap_p a)

include b
lemma no_band :
    ∀ᵐ v : Pair,v.1∈J g l → outX g h v=0 →
      column g h l v ≤ (height g l+Large.gap g)*β g l +
        (∫ x in Arms.H g l (height g l+Large.gap g),R g l x) - height g l*w g l v.1 := by
  have hg := a.flat.meas
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (inside_faces a b c)] with v hv hy ho
  let S := Arms.H g l (β g l)
  have hs : MeasurableSet S := H_meas ..
  let k := height g l+Large.gap g
  let F := fun i => (k-incoming g h l (i,v.1))*W h i v.1 v.2
  have hi : Integrable F volume := term_int g l c.blocks.meas v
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
      (by rw [mul_one];exact le_add_of_nonneg_right (gap_p a).le))
  have hr : (∫ i in J g l \ S,F i) ≤ ∫ i in J g l \ S,probe g l i := by
    refine setIntegral_mono_ae_restrict hi.integrableOn (probe_bd hg l).int.integrableOn ?_
    apply (ae_restrict_iff' (band_of_high g l)).mpr
    filter_upwards [hv hy] with i hh hx
    dsimp only [F]
    by_cases hw : h (i,v.1,v.2)=true
    · rw [W_true hw,mul_one]
      exact (hh hx.1).2
    rw [W_false hw,mul_zero]
    exact probe_nn ..
  rw [integral_sub (integrable_const _) (hc.const_mul _).integrableOn,
    setIntegral_const,smul_eq_mul,show volume.real S=β g l from H_mass
      (β_pos a c).le (β_cap g l),integral_const_mul] at hl
  rw [setIntegral_sdiff hs hi.integrableOn (H_J ..),probe_eq hg l] at hr
  rw [column,ho,mul_zero,add_zero]
  change (∫ i in J g l,F i) ≤ k*β g l + _ - height g l*(∫ i in S,defect g l (i,v.1))
  linarith only [hl,hr]

#print axioms no_band
end Colouring.Continuum.Residual.Mark
