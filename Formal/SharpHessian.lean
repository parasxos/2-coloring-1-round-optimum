module

public import SharpHessianLaw
public import StrictEqualArea

@[expose] public section


/-! P11. On a low interval whose two-rank kernel separates, every
change of probability law is a null direction. Test that direction
against the terminal law and use a shrinking interval at zero. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Hessian

open Collapse ZPlateau
variable {f : Rule} {g h k : I → ℝ} {S T : Set I} {s m : I}

theorem flat_pair (hf : Measurable f) (hg : Law S g) (hh : Law S h)
    {A : I → ℝ} (hi : Integrable A volume)
    (hk : ∀ᵐ p:I×I, p.1 ∈ S → p.2 ∈ S → kernel f p.1 p.2 = A p.1+A p.2) :
    pair f g h = avg g A + avg h A :=
  le_antisymm (pair_le hf hg hh hi hi (hk.mono fun _ he hx hy => (he hx hy).le))
    (pair_ge hf hg hh hi hi (hk.mono fun _ he hx hy => (he hx hy).ge))

theorem flat_test (hf : Selected f) (hg : Law S g) (hh : Law S h) (hl : Law T k)
    {A : I → ℝ} (hi : Integrable A volume)
    (hk : ∀ᵐ p:I×I, p.1 ∈ S → p.2 ∈ S → kernel f p.1 p.2 = A p.1+A p.2) :
    avg g A + pair f g k = avg h A + pair f h k := by
  have hb : Bounded (g-h) := hg.bd.sub hh.bd
  have hz : Tree.quadratic 1 (event f) (g-h) = 0 := by
    have e : 2*Tree.quadratic 1 (event f) (g-h) = pair f (g-h) (g-h) :=
      kernel_quad hf.meas (dir hb)
    rw [pair_sub_left hf.meas hg.bd hh.bd hb,
      pair_sub_right hf.meas hg.bd hg.bd hh.bd,pair_sub_right hf.meas hh.bd hg.bd hh.bd,
      flat_pair hf.meas hg hg hi hk,flat_pair hf.meas hg hh hi hk,
      flat_pair hf.meas hh hg hi hk,flat_pair hf.meas hh hh hi hk] at e
    linarith only [e]
  have hw : Bounded (g+k) := hg.bd.add hl.bd
  have he : 2*Tree.polar 1 (event f) (g+k) (g-h) = pair f (g+k) (g-h) :=
    kernel_polar hf.meas (dir hw) (dir hb)
  rw [hf.best.null_direction (event_meas hf.meas) (dir hw) (dir hb) hz,pair_symm,
    pair_sub_left hf.meas hg.bd hh.bd hw,pair_add_right hf.meas hg.bd hg.bd hl.bd,
    pair_add_right hf.meas hh.bd hg.bd hl.bd,flat_pair hf.meas hg hg hi hk,
    flat_pair hf.meas hh hg hi hk] at he
  linarith only [he]

lemma Law.enlarge {U : Set I} (hg : Law U g) (h : U ⊆ S) : Law S g :=
  ⟨hg.bd,hg.pos,hg.total,fun x he => hg.supp x (fun hu => he (h hu))⟩

set_option maxHeartbeats 600000 in
theorem low_flat (a : Low f s m) (hm : mixed f s m) {k : I→ℝ} (hi : Integrable k volume)
    (hk : ∀ᵐ p:I×I, p.1<s → p.2<s → F₂ f p.1 p.2 = k p.1) {D : ℝ}
    (hb : ∀ᵐ x:I, x<s → k x ∈ Icc (D-q f*V f x) (D-(q f-area f/u f)*V f x)) :
    ∀ᵐ x:I, x<s → V f x = 0 := by
  have hf := a.term.sel
  have hq := qpos hf
  let d := q f-area f/u f-bCut f
  have hd : 0 < d := by
    have ht := (div_lt_iff₀ (upos hf)).mpr a.small
    unfold d
    linarith only [ht]
  have vmono : Monotone (V f) := fun _ _ h => sub_le_sub_right
    (show (_:ℝ) ≤ _ from upperTrace_mono (flipOuter_alt hf.alt) h) _
  let A := fun x => k x + m₁ f x - 6*value f
  have ha : Integrable A volume := (hi.add (m₁_int hf.meas)).sub (integrable_const _)
  have he : ∀ᵐ p:I×I, p.1 ∈ Iio s → p.2 ∈ Iio s → kernel f p.1 p.2 = A p.1+A p.2 := by
    have mp : MeasurePreserving (Prod.swap : I × I → I × I) volume volume :=
      Measure.measurePreserving_swap
    filter_upwards [hk,mp.quasiMeasurePreserving.ae hk] with p hp hp'
    intro hx hy
    unfold kernel A
    rw [hp hx hy,show F₂ f p.2 p.1 = k p.2 from hp' hy hx]
    ring
  obtain ⟨C,hm⟩ := hm
  let J := uniform (Ioo m 1)
  have hj : Law (Ioi m) J := interval_law a.term.high Ioo_subset_Ioi_self
  have hb' : ∀ᵐ p:I×I, p.1<s → p.2>m →
      D+C-18*value f-q f*V f p.1 ≤ kernel f p.1 p.2 + A p.1 - m₁ f p.2 ∧
      kernel f p.1 p.2 + A p.1 - m₁ f p.2 ≤ D+C-18*value f-d*V f p.1 := by
    filter_upwards [hm,(Measure.quasiMeasurePreserving_fst (ν:= (volume : Measure I))).ae hb]
      with p hp hb
    intro hx hy
    unfold kernel A d
    constructor
    · linarith only [(hp hx hy).1,(hb hx).1]
    · linarith only [(hp hx hy).2,(hb hx).2]
  filter_upwards [volume.ae_ne (0:I)] with x hx
  intro hxs
  have hx0 : 0 < x := lt_of_le_of_ne x.2.1 hx.symm
  have hxv : 0 ≤ V f x := sub_nonneg.mpr (lowerCut_le_upperTrace _ hx0)
  by_contra hn
  have hv : 0 < V f x := lt_of_le_of_ne hxv (Ne.symm hn)
  have ht : (lowerCut (flipOuter f):ℝ) < t f + d*V f x/q f :=
    lt_add_of_pos_right _ (by positivity)
  obtain ⟨r,hr⟩ := exists_between ht
  let w : I := ⟨r,by linarith only [hr.1,(lowerCut (flipOuter f)).2.1],
    by
      by_cases hw : r ≤ 1
      · exact hw
      have hh : d ≤ q f := by
        have h₀ := div_nonneg (area_nonneg hf.meas hf.alt hf.min) (upos hf).le
        unfold d
        linarith only [h₀,(bCut_box f).1]
      have h₁ : t f + d * V f x/q f ≤ 1 := by
        rw [← le_sub_iff_add_le',div_le_iff₀ hq]
        exact (mul_le_mul_of_nonneg_right hh hv.le).trans (by
          rw [mul_comm (1-t f)]
          exact mul_le_mul_of_nonneg_left (sub_le_sub_right
            (upperTrace (flipOuter f) x).2.2 _) hq.le)
      exact hr.2.le.trans h₁⟩
  have hcut : lowerCut (flipOuter f) < w := hr.1
  obtain ⟨i,hi'⟩ := iInf_lt_iff.mp hcut
  obtain ⟨hi0,hii⟩ := iInf_lt_iff.mp hi'
  have hg : Law (Ioo x s) (uniform (Ioo x s)) := interval_law hxs subset_rfl
  have hh : Law (Ioo 0 (min i s)) (uniform (Ioo 0 (min i s))) :=
    interval_law (lt_min hi0 a.pos) subset_rfl
  have hs : Ioo (0:I) (min i s) ⊆ Iio s := fun _ h => lt_of_lt_of_le h.2 (min_le_right _ _)
  let c := D+C-18*value f-d*V f x
  let c' := D+C-18*value f-q f*V f i
  have hc : c < c' := by
    have hw : V f i < d*V f x/q f := by
      have h₀ : (upperTrace (flipOuter f) i:ℝ) < r := hii
      unfold V
      exact sub_lt_iff_lt_add'.mpr (h₀.trans hr.2)
    unfold c c'
    linarith only [(lt_div_iff₀ hq).mp hw]
  have hu := pair_le hf.meas hg hj (a:=fun z => c-A z) ((integrable_const _).sub ha)
    (m₁_int hf.meas) (by
      filter_upwards [hb'] with p hp
      intro hx hy
      linarith only [(hp hx.2 hy).2,mul_le_mul_of_nonneg_left (vmono hx.1.le) hd.le,
        show c = D+C-18*value f-d*V f x from rfl])
  have hl := pair_ge hf.meas hh hj (a:=fun z => c'-A z) ((integrable_const _).sub ha)
    (m₁_int hf.meas) (by
      filter_upwards [hb'] with p hp
      intro hx hy
      have hii := (lt_min_iff.mp hx.2).1
      linarith only [(hp (hs hx) hy).1,mul_le_mul_of_nonneg_left (vmono hii.le) hq.le,
        show c' = D+C-18*value f-q f*V f i from rfl])
  rw [avg_sub hg.bd (integrable_const _) ha,avg_const,hg.total] at hu
  rw [avg_sub hh.bd (integrable_const _) ha,avg_const,hh.total] at hl
  have heq := flat_test hf (hg.enlarge Ioo_subset_Iio_self) (hh.enlarge hs) hj ha he
  linarith only [heq,hl,hu,hc]

#print axioms low_flat
end Colouring.Continuum.Hessian
