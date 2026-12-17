module

public import TreeSplitAdjust

@[expose] public section


/-! A09. A density mark on the interval between the two low cuts.
Its contribution to the combined section price is strictly negative
at a vanishing ordinary split gain. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip.Split
open ZPlateau Colouring.Tree
open Collapse (Bounded bbits)

variable {f g h k : Rule} {e X s m l β r d : I} {w : I → ℝ} {Y Z : Set I}

def middle (g : Rule) := Ioo (lowerCut (flipOuter g)) (lowerCut g)
def mark (g : Rule) := (middle g).indicator (1 : I → ℝ)
def subarea (g : Rule) := ∫ z in Iio (lowerCut g), mark g z * width g z

lemma bmark (g : Rule) : Bounded (mark g) := Bounded.one.indicator measurableSet_Ioo
lemma bweight {v : I → ℝ} (h : Bounded v) (c : ℝ) : Bounded (weight v c) :=
  (Bounded.const _).add ((Bounded.const _).mul h)

lemma high_weight {z : I} (c : ℝ) (hz : lowerCut g < z) : weight (mark g) c z = 1 := by
  simp [weight,mark,middle,indicator,hz.not_gt]

lemma high_mass {S : Set I} (hs : MeasurableSet S) (he : S ⊆ Ioi (lowerCut g)) (c : ℝ) :
    (∫ z in S, weight (mark g) c z) = volume.real S := by
  rw [setIntegral_congr_fun hs (show EqOn (weight (mark g) c) (fun _ => (1:ℝ)) S from
    fun _ hz => high_weight c (he hz)),setIntegral_const,smul_eq_mul,mul_one]

lemma extra_mass {S : Set I} (he : middle g ⊆ S) (c : ℝ) :
    (∫ z in S, weight (mark g) c z) = volume.real S+c*volume.real (middle g) := by
  unfold weight
  rw [integral_add (integrable_const _) (((bmark g).int.const_mul _).integrableOn),
    integral_const_mul,setIntegral_const,smul_eq_mul,mul_one,mark,
    integral_indicator_one (show MeasurableSet (middle g) from measurableSet_Ioo),
    measureReal_def,measureReal_def (volume.restrict S),Measure.restrict_apply
    (show MeasurableSet (middle g) from measurableSet_Ioo),inter_eq_left.mpr he]
  rfl

lemma base_weight (g : Rule) (c : ℝ) : base g (weight (mark g) c) = -u g := by
  have hv : (∫ z, weight (mark g) c z) = 1+c*volume.real (middle g) := by
    simpa [probReal_univ] using extra_mass (subset_univ (middle g)) c
  rw [base,hv,upper,upper,high_mass measurableSet_Ioi (Subset.refl _) c,
    extra_mass (g:=g) (S:=Ioi (lowerCut (flipOuter g))) (fun _ h => h.1) c]
  simp only [measureReal_def volume (Ioi _),unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (lowerCut g).2.2),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (lowerCut (flipOuter g)).2.2)]
  unfold ZPlateau.u ZPlateau.t ZPlateau.q
  ring

lemma subarea_le (a : Endpoint f g e X s m) : subarea g ≤ area f := by
  rw [← a.area_left]
  have hi := width_int a.flat.meas a.flat.alt
  have hb : ∀ z, |mark g z| ≤ (1:ℝ) := by
    intro z
    by_cases hz : z ∈ middle g <;> simp [mark,hz]
  apply setIntegral_mono_on_ae (hi.bdd_mul (bmark g).meas.aestronglyMeasurable
    (Eventually.of_forall (fun z => (Real.norm_eq_abs _).trans_le (hb z)))).integrableOn
    hi.integrableOn measurableSet_Iio
  filter_upwards [width_range a.flat.meas a.flat.alt a.flat.opt] with z hz h
  exact mul_le_of_le_one_left (hz h).1 ((le_abs_self _).trans (hb z))

lemma width_weight (a : Endpoint f g e X s m) (c : ℝ) :
    (∫ z in Iio (lowerCut g), weight (mark g) c z * (1*width g z)) =
      area f+c*subarea g := by
  rw [← a.area_left]
  have hi := width_int a.flat.meas a.flat.alt
  have hs : Integrable (fun z => mark g z*width g z) volume := by
    obtain ⟨B,hB⟩ := (bmark g).bound
    exact hi.bdd_mul (bmark g).meas.aestronglyMeasurable
      (Eventually.of_forall fun z => (Real.norm_eq_abs _).trans_le (hB z))
  simp only [weight,one_mul,add_mul,mul_assoc]
  rw [integral_add hi.integrableOn (hs.const_mul c).integrableOn,integral_const_mul]
  rfl

lemma dual_weight (a : Endpoint f g e X s m) (c : ℝ) :
    (∫ z in Iio (lowerCut (flipOuter g)), weight (mark g) c z * ((1+c)*width (flipOuter g) z)) =
      (1+c)*area (flipOuter f) := by
  rw [← a.area_right,area,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Iio
  intro z hz
  simp [weight,mark,middle,indicator,(show z < lowerCut (flipOuter g) from hz).not_gt]

lemma dual_lt (a : Endpoint f g e X s m) {z : I} (hz : z < lowerCut (flipOuter g)) :
    upperTrace (flipOuter g) z < lowerCut g := by
  obtain ⟨y,hy,hy',he⟩ := regular_between z.2.1 (show (z:ℝ)<lowerCut (flipOuter g) from hz)
    (lowerCut _).2.2 a.dual
  apply lt_of_le_of_lt (upperTrace_mono a.flat.flip.alt (show z ≤ y from hy.le))
  rw [he,a.left]
  rw [a.right] at hy'
  have hv := V_upper f hy'
  unfold Hessian.V at hv
  change (upperTrace (flipOuter f) y:ℝ) < q f
  linarith only [hv,a.vm_cap.trans_le (min_le_right _ _),a.active.proj.less]

lemma adjust_mark (a : Endpoint f g e X s m) (hd : σ (firstLow f) ≤ d) (hr : d ≤ r) (c : ℝ) :
    adjust g r d (weight (mark g) c) = adjust g r d 1 +
      c*(subarea g-u f*(q f-t f)-area (flipOuter f)) := by
  have hq := gap a hd
  have hw := bweight (bmark g) c
  have hc : ∀ z, z < lowerCut (flipOuter g) → ∀ x, lowerCut (flipOuter g) < x →
      x < upperTrace (flipOuter g) z → weight (mark g) c x = 1+c := by
    intro z hz x hx hx'
    have hm : x ∈ middle g := ⟨hx,hx'.trans (dual_lt a hz)⟩
    simp [weight,mark,hm]
  have hi : middle g ⊆ Ioo (lowerCut (flipOuter g)) d := fun _ h => ⟨h.1,h.2.trans hq⟩
  rw [adjust_one a hd hr,adjust,adjust_form a.firstLow_term.flip hw hd hc,
    adjust_form a.firstLow_term hw (c:=1) (hd.trans hr) (fun _ _ _ h _ => high_weight c h),
    base_weight,a.u_eq,width_weight a,dual_weight a,extra_mass hi,
    high_mass measurableSet_Ioo (show Ioo (lowerCut g) r ⊆ Ioi (lowerCut g) from fun _ h => h.1),
    middle,massIoo ((Layer.order a).trans hq).le,massIoo (Layer.order a).le,massIoo (hq.le.trans hr)]
  change ((d:ℝ)-t g+c*(q g-t g))* -u f-(1+c)*area (flipOuter f)-
    (((r:ℝ)-q g)* -u f-(area f+c*subarea g)) = _
  rw [a.t_eq,a.q_eq]
  ring

#print axioms adjust_mark
end Colouring.Continuum.Strip.Split
