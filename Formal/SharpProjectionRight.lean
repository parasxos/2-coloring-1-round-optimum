module

public import SharpProjectionMissing
public import SharpProjectionTail

@[expose] public section


/-! P06. Assuming a gap on the first side, the inverse second trace
cannot reach its endpoint below one. Nor can that trace exceed its
projection length below an arbitrarily short enlargement of the
other upper projection. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open Colouring.Tree

variable {f : Rule}

lemma above_upper_bit (ha : Alternating f) {x i : I}
    (hi : i < upperTrace f x) : (outDeg f (x,i):ℝ) ≠ 0 :=
  fun e => hi.not_ge (le_of_outDeg_zero ha e)

lemma gap_constraint (ha : Alternating f) {x i : I}
    (hr : upperTrace f x = 1) (hi : i < 1)
    (hp : ∀ᵐ l : I, f (x,i,l) = true ↔ (inDeg f (x,i):ℝ) + outDeg f (i,l) < 1)
    (hn : upperCut (flipOuter f) ≤ (inDeg f (x,i):ℝ))
    (hfull : ∀ᵐ y : I, upperCut (flipOuter f) < (y:ℝ) → threshold f (i,y) = 1) :
    False := by
  have he : volume {l | f (x,i,l) = true} ≠ 0 := fun h =>
    above_upper_bit ha (hi.trans_eq hr.symm) ((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr h)
  obtain ⟨l,hl,hp',hl'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae he
    (ae_restrict_of_ae (hp.and (volume.ae_ne (1:I))))
  let M : I := ⟨upperCut (flipOuter f),upperCut_box _⟩
  have hm : Ioi M ≤ᵐ[volume] {y | f (i,l,y) = true} := by
    filter_upwards [hfull] with y hy
    intro hy'
    have h₀ : l < 1 := lt_of_le_of_ne l.2.2 hl'
    exact bit_of_lt ha (h₀.trans_eq (hy hy').symm)
  have he := len_ae hm
  rw [measureReal_def volume (Ioi M),unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr M.2.2)] at he
  change 1-upperCut (flipOuter f) ≤ (outDeg f (i,l):ℝ) at he
  linarith only [hn,he,hp'.mp hl]

theorem gap_sides (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    (hn : volume {p | threshold f p = 1} ≠ 0)
    (hgap : upperCut f < plateauCut f)
    (hM : upperCut (flipOuter f) = plateauCut (flipOuter f))
    {z : I} (hz : 1-upperCut (flipOuter f) < (z:ℝ)) (hz' : z ≤ lowerCut f)
    (hv : (upperTrace f z:ℝ) + lowerCut (flipOuter f) < 1) :
    (∀ i : I, i < 1 → inverseTrace (flipOuter f) i < upperCut (flipOuter f)) ∧
    ∀ v : I, 1-upperCut f < (v:ℝ) → upperCut (flipOuter f) < (upperTrace (flipOuter f) v:ℝ) := by
  let g := flipOuter f
  have hp := upperCut_lt ha hn
  have hp' := upperCut_lt (flipOuter_alt ha) (flip_plateau_pos hn)
  have hs := plateau_sign hf ha h hp hp'
  have he := after_response h hf
  rw [Measure.volume_eq_prod] at hs he
  have hsa := Measure.ae_ae_of_ae_prod hs
  obtain ⟨δ,y,hd,hy,hy',hk⟩ := zero_column hf ha h (sub_nonneg.mpr hp'.le) hz hv
  have hm := gap_incoming hf ha h (sub_nonneg.mpr hp'.le) hy hk
  obtain ⟨x,hx,hx',hi,hj,hl,hr,ht⟩ := regular_between (upperCut_box f).1 hgap (plateauCut_box f).2
    ((inv_projection hf ha h hp hp').and ((inv_projection_outer hf ha h).and
      (hsa.and (hm.and (Measure.ae_ae_of_ae_prod he)))))
  have hxn := plateau_before_cut ha hx'
  have hx₀ := upper_after_cut ha hx
  have hae : inverseTrace f x = 1-upperCut g := by
    have hu := hj hx₀
    rw [← hM] at hu
    exact le_antisymm (hi.1 hxn) hu
  have hyx : y < x := hy'.trans_le (hz'.trans (show lowerCut f ≤ x from
    ((upper_cut_ge hf ha h).trans hx.le)))
  constructor
  · intro i hu
    obtain ⟨w,hw,hh⟩ := high_hit hu hl
    have hh' := lt_of_not_ge (mt hh.mpr (hxn w hw.2).ne)
    change inverseTrace f x + inverseTrace g w < 1 at hh'
    have he := inverseTrace_mono g hw.1.le
    change inverseTrace g i < upperCut g
    linarith only [hae,hh',he]
  · intro v hw
    by_contra! hle
    obtain ⟨w,hw₁,hw₂,_⟩ := regular_between (sub_nonneg.mpr v.2.2) (sub_lt_comm.mp hw)
      hp.le (show ∀ᵐ _ : I, True from Eventually.of_forall fun _ => trivial)
    have hu := upper_before_cut ha hw₂
    have hd' : σ δ < 1 := show 1 - (δ:ℝ) < 1 from sub_lt_self _ hd
    obtain ⟨i,hi',hs',ht'⟩ := high_hit (max_lt hu hd') (hsa.and ht)
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hi'.1
    have a₀ := le_inverseTrace ha h₁.le
    have a₁ : upperCut g ≤ (inDeg f (x,i):ℝ) := by
      have hh := hr hyx hae i h₂
      change 1 - (1 - upperCut g) ≤ (inDeg f (x,i):ℝ) at hh
      linarith only [hh]
    apply gap_constraint (x:=x) ha hx₀ hi'.2 ht' a₁
    filter_upwards [hs'] with j hj
    intro hq
    have h₀ : upperTrace g v ≤ j := hle.trans hq.le
    have hb := le_inverseTrace (flipOuter_alt ha) h₀
    apply hj.mpr
    change 1 ≤ inverseTrace f i + inverseTrace g j
    linarith only [a₀,hb,hw₁]

#print axioms gap_sides
end Colouring.Continuum
