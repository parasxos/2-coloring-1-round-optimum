module

public import DeleteTrial
public import DeleteLaw
public import StrictChild
public import TreeCollapseLow

@[expose] public section


/-! F11 via pair deletion. The positive price uses the actual inversion
theorem before replacing trace integrals with the areas in the balance. -/
open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open Colouring.Tree Removal
variable {f : Rule} {τ : ℝ}

lemma Onset.separated_zero (a : Onset τ f) : P₂ f (lowerCut (flipOuter f)) = 0 := by
  let c := lowerCut (flipOuter f)
  have hl : MeasurePreserving left volume volume := measurePreserving_snd.comp rot_pres
  have hr : MeasurePreserving (fun p : Tree.Quad => p.2.2.2) volume volume :=
    measurePreserving_snd.comp (measurePreserving_snd.comp measurePreserving_snd)
  have he : Removal.separated f c =ᵐ[volume] ∅ := by
    filter_upwards [hl.quasiMeasurePreserving.ae (Collapse.outside_zero a),
      (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure T))).ae (volume.ae_ne c),
      hr.quasiMeasurePreserving.ae (volume.ae_ne c)] with p hp hx hy
    exact iff_of_false (fun h => hp (lt_of_le_of_ne h.2.1 hx) _
      (lt_of_le_of_ne h.2.2.2.2 hy) h.1.1 h.1.2) (notMem_empty _)
  rw [P₂,measureReal_congr he,measureReal_empty]

lemma Removal.total_width (hf : Measurable f) (ha : Alternating f)
    (hi : ∀ᵐ y : I, y < lowerCut f → width f y = (upperTrace f y:ℝ) - lowerCut f) (τ : ℝ) :
    total f τ (lowerCut f) = (lowerCut f:ℝ)*((lowerCut f:ℝ)-(1-τ)) + area f := by
  let c := lowerCut f
  have he : (∫ i in Iic c, margin f τ i) = ∫ i in Iio c, ((c:ℝ)-(1-τ)) + width f i := by
    rw [← integral_indicator measurableSet_Iic,← integral_indicator measurableSet_Iio]
    apply integral_congr_ae
    filter_upwards [volume.ae_ne c,hi] with i hn h
    rcases hn.lt_or_gt with h'|h'
    · rw [indicator_of_mem (show i ∈ Iic c from h'.le),indicator_of_mem (show i ∈ Iio c from h'),
        h h']
      unfold margin c
      ring
    rw [indicator_of_notMem (show i ∉ Iic c from h'.not_ge),
      indicator_of_notMem (show i ∉ Iio c from h'.not_gt)]
  rw [total,he,integral_add (integrable_const _) (width_int hf ha).integrableOn,
      setIntegral_const,smul_eq_mul,massIio]
  rfl

theorem Onset.equal_comparison (a : Onset τ f) (he : lowerCut (flipOuter f) = lowerCut f) :
    let w := (lowerCut f:ℝ)
    let g := retained (event f) (lowerCut f)
    τ*M (event f)-J (event f) - (τ*M g-J g + τ*w*(1-w^2)-w^2*(1-w)^2) ≤
      area f*area (flipOuter f)+w*penalty f τ := by
  have hq := a.cuts.2.2.2.2.1
  rw [he] at hq
  have hp := no_peak_of a.alt (a.response.mono (fun _ hx => hx.mp)) (s:=lowerCut f)
    (by linarith only [hq,a.lt])
  have hd := pair_deletion a.meas a.best hp
  have hz := a.separated_zero
  rw [he] at hz
  dsimp only at hd ⊢
  rw [(a.contact.moments a.pos).2.2,hz] at hd
  have hb := a.bottom_eq
  dsimp only at hb
  rw [he] at hb
  have ht := total_width (flipOuter_meas a.meas) (flipOuter_alt a.alt) a.inverse_widths.2 τ
  rw [he] at ht
  have h := payoff_bound a.meas a.alt a.two_optimal.1 (lowerCut f)
  rw [ht,total_width a.meas a.alt a.inverse_widths.1] at h
  linarith only [hd,h,congrArg (fun x : ℝ => (lowerCut f:ℝ)*x) hb]

def contactGap (G d w : ℝ) :=
  let τ := 1-d
  let S := 1-w
  let K := 2*S-τ
  τ/3+8*G*τ^4 - (τ*w*(1-w^2)-w^2*S^2 + S^3*(τ-S+K/3)+8*G*K^4)

lemma Removal.tilted_child (hf : Measurable f) {c : I} (hc : c < 1)
    (hp : 0 < 2*(1-(c:ℝ))-τ) :
    let S := 1-(c:ℝ)
    let K := 2*S-τ
    let r := retained (event f) c
    τ*M r - J r ≤ S^3*(τ-S+K/3)+8*gamma*K^4 := by
  obtain ⟨g,hg,hc,hm,hj⟩ := child_cube hf hc
  have hu := support_on_cube hp (Tree.flip_meas (σ c) hg) (flip_sub (σ c) g)
  rw [flip_M hg hc,flip_J hg hc,hm,hj,show (σ c:ℝ) = 1-(c:ℝ) from rfl] at hu
  dsimp only
  linarith only [hu]

theorem Onset.equal_gap (a : Onset τ f) (he : lowerCut (flipOuter f) = lowerCut f) :
    let w := (lowerCut f:ℝ)
    contactGap gamma (1-τ) w ≤ area f*area (flipOuter f)+w*penalty f τ := by
  have hq := a.cuts.2.2.2.2.1
  rw [he] at hq
  have hh := tilted_child a.meas (show lowerCut f < 1 from
    unitInterval.coe_lt_one.mp (by linarith only [hq])) (τ:=τ) (by linarith only [hq,a.lt])
  have hb := a.equal_comparison he
  dsimp only [contactGap] at hh hb ⊢
  rw [sub_sub_cancel]
  linarith only [hh,hb,a.contact.1]

end Colouring.Continuum
#print axioms Colouring.Continuum.Onset.equal_gap
