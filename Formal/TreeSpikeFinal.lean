module

public import TreeSpikeLaw

@[expose] public section


/-! A06 and A10. Vanishing on a longer interval contradicts the
definition of the full common interval. The argument does not assume
that the two traces start to increase at the same rank. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Endpoint
open ZPlateau Hessian

private lemma vanish {v r J C w z : ℝ} (hv : 0 ≤ v) (hr : 0 ≤ r)
    (hj : J ≤ 0.022*v) (hw : 1/3 < w) (hz : 0.254 < z) (hc : 4*C < 0.092)
    (h : max (z*v+w*r-J) 0 ^ 2 ≤ 4*C*(r*v)) : v = 0 ∧ r = 0 := by
  have hh : 0.23*(v+r) ≤ max (z*v+w*r-J) 0 :=
    (show 0.23*(v+r) ≤ z*v+w*r-J by
      linarith only [mul_le_mul_of_nonneg_right hw.le hr,mul_le_mul_of_nonneg_right hz.le hv,
        hj,hr,hv]).trans (le_max_left _ _)
  have he := (pow_le_pow_left₀ (by positivity) hh 2).trans (h.trans
    (mul_le_mul_of_nonneg_right hc.le (mul_nonneg hr hv)))
  constructor
  · apply le_antisymm _ hv
    by_contra! h'
    linarith only [he,sq_pos_of_pos h',sq_nonneg r,mul_nonneg hr hv]
  apply le_antisymm _ hr
  by_contra! h'
  linarith only [he,sq_pos_of_pos h',sq_nonneg v,mul_nonneg hr hv]

variable {f g : Rule} {e X s m r : I} (a : Endpoint f g e X s m)
include a

lemma spike_vanish (hr : r < lowerCut (flipOuter g)) (h : SpikeExclusion g r)
    {w : I → ℝ} (hw : Law (Iio r) w) :
    avg w (V g) = 0 ∧ avg w (V (flipOuter g)) = 0 := by
  have hg := hw.enlarge (Iio_subset_Iio hr.le)
  have he : Tree.quadratic 1 (event g) (endWeight s) = (s:ℝ)^2 * (-hessianCost f) := by
    rw [a.quad,hessianCost,neg_sub]
  have hh := spike_discriminant a.flat a.init (mixed_general a) a.sm hg a.row_zero he hw
    (spike_F a hr h)
  dsimp only at hh
  rw [a.upper,a.pin,a.q_eq,a.b_eq,a.t_eq,sub_self,mul_zero,sub_zero] at hh
  exact vanish (avg_V_pos a.flat.alt hw) (avg_V_pos a.flat.flip.alt hw)
    (avg_row_bound a.flat.alt hg a.row_left) a.scalar.1 a.scalar.2.2.1 a.scalar.2.2.2.2.1 hh

lemma spike_flat (hr : r < lowerCut (flipOuter f)) (h : SpikeExclusion g r) (hp : 0 < r) :
    FlatLow f r := by
  let c := a.common
  have hl : r < lowerCut (flipOuter g) := hr.trans_eq a.right.symm
  have hv : ∀ x : I, 0 < x → x < r → upperTrace g x = lowerCut g ∧
      upperTrace (flipOuter g) x = lowerCut (flipOuter g) := by
    intro x hx l
    have hg := interval_law l (S:=Iio r) (fun _ hz => hz.2)
    have hg' := interval_law l (S:=Ioo x r) (Subset.refl _)
    obtain ⟨hy,hz⟩ := a.spike_vanish hl h hg
    have hv (u : Rule) (ha : Alternating u)
        (he : avg (uniform (Ioo x r)) (V u) = 0) : V u x = 0 := by
      apply le_antisymm _ (V_pos _ hx)
      exact (hg'.le_avg (V_bd ha).int
        (Eventually.of_forall fun _ h' => V_mono ha h'.1.le)).trans_eq he
    exact ⟨Subtype.ext (sub_eq_zero.mp (hv _ a.flat.flip.alt hz)),
      Subtype.ext (sub_eq_zero.mp (hv _ a.flat.alt hy))⟩
  refine ⟨c.meas,c.alt,c.opt,hp,hr.le.trans a.active.sel.orient,hr.le,c.gap,c.cap,c.cap',?_,?_⟩
  · filter_upwards [volume.ae_ne (0:I),a.trace] with x hx he l
    rw [← he,(hv x (lt_of_le_of_ne x.2.1 hx.symm) l).1,a.left]
  filter_upwards [volume.ae_ne (0:I),a.dual] with x hx he l
  rw [← he,(hv x (lt_of_le_of_ne x.2.1 hx.symm) l).2,a.right]

lemma no_exclusion (h : ∃ r : I, firstLow f < r ∧ r < lowerCut (flipOuter f) ∧ SpikeExclusion g r) :
    False := by
  obtain ⟨r,hl,hr,he⟩ := h
  exact hl.not_ge (le_sSup (s:={i : I | FlatLow f i})
    (a.spike_flat hr he (a.firstLow_flat.pos.trans hl)))

theorem spike_short (hB : 0 < area (flipOuter f)) : bCut f < 0.258*t f :=
  lt_of_not_ge fun hb => a.no_exclusion (a.exclude_wide hB hb)

theorem spike_impossible (hB : 0 < area (flipOuter f)) (h : SpikeFloor f g) : False :=
  a.no_exclusion (a.exclude_floor hB h)

#print axioms spike_short
#print axioms spike_impossible
end Colouring.Continuum.Endpoint
