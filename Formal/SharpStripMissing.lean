module

public import SharpStripTail

@[expose] public section


/-! A07. A deterministic description of the set of missing rows.
No continuity at the last full row is needed. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
open Collapse (Bounded)

variable {f g h : Rule} {e X s m l y : I} {p : Blocks}

abbrev J (g : Rule) (l : I) := Ioo (lowerCut g) (σ l)
abbrev F (g : Rule) (l : I) := fullRows (lowerCut g) (σ l) (centralTrace g l)
abbrev L (g : Rule) (l : I) := (σ l:ℝ)-q g
abbrev M (g : Rule) (l x : I) := L g l - row (lowerCut g) (σ l) (centralTrace g l) x
abbrev dM (g : Rule) (l : I) := missing (lowerCut g) (σ l) (centralTrace g l)
abbrev High (g : Rule) (l : I) := Ioo (edge g) (σ l)
abbrev Low (g : Rule) := Ioo (lowerCut g) (edge g)

lemma M_bd (hg : Measurable g) (l : I) : Bounded (M g l) :=
  (Bounded.const _).sub (row_bd (central_bd hg l) _ _)

lemma M_inc (hg : Measurable g) (ha : Alternating g) (l : I) : Monotone (M g l) := by
  intro x y he
  refine sub_le_sub_left ?_ _
  exact setIntegral_mono_on
    ((central_bd hg l).comp (measurable_const.prodMk measurable_id)).int.integrableOn
    ((central_bd hg l).comp (measurable_const.prodMk measurable_id)).int.integrableOn
    measurableSet_Ioo fun z _ => central_anti ha l (show (x,z)≤(y,z) from ⟨he,le_rfl⟩)

lemma M_pos (hg : Measurable g) (hi : lowerCut g ≤ σ l) (x : I) : 0 ≤ M g l x :=
  sub_nonneg.mpr (row_cap hg hi x)

lemma M_vanish (hg : Measurable g) (ha : Alternating g) (hy : y ∈ J g l)
    (hy' : (y:ℝ)-q g < rows g l) : M g l y = 0 := by
  have he : ¬ F g l ⊆ Ioo (lowerCut g) y := by
    intro hs
    exact hy'.not_ge ((measureReal_mono (μ:=volume) hs).trans_eq (massIoo hy.1.le))
  obtain ⟨x,hx,hx'⟩ := not_subset.mp he
  have hh : y ≤ x := le_of_not_gt fun hh => hx' ⟨hx.1.1,hh⟩
  exact le_antisymm ((M_inc hg ha l hh).trans_eq (sub_eq_zero.mpr hx.2.symm))
    (M_pos hg (hy.1.trans hy.2).le y)

lemma left_core (a : Selected g) : lowerCut g < edge g :=
  show q g < (edge g:ℝ) from sub_pos.mp ((u_edge g).symm.trans_gt (upos a))

lemma right_core (a : Endpoint f g e X s m) (b : Prefix f g h l p) : edge g ≤ σ l :=
  unitInterval.symm_le_symm.mpr (b.flat.trans a.firstLow_term.leR)

lemma low_mass (a : Selected g) : volume.real (Low g)=u g :=
  (massIoo (left_core a).le).trans (u_edge g).symm

lemma high_mass (a : Endpoint f g e X s m) (b : Prefix f g h l p) :
    volume.real (High g l)=t f-l := by
  rw [High,massIoo (right_core a b),edge,unitInterval.coe_symm_eq,unitInterval.coe_symm_eq,
    ← a.t_eq,t,q]
  ring

lemma L_eq (g : Rule) (l : I) : L g l=u g+(t g-l) := by
  rw [L,unitInterval.coe_symm_eq,u]
  ring

lemma missing_split (a : Endpoint f g e X s m) (b : Prefix f g h l p) :
    dM g l=(∫ x in Low g, M g l x)+∫ x in High g l, M g l x :=
  split_interval (M_bd a.flat.meas l).int (left_core a.term.sel).le (right_core a b)

lemma low_zero (a : Endpoint f g e X s m) (b : Prefix f g h l p) (hp : u g ≤ rows g l) :
    (∫ x in Low g, M g l x)=0 := by
  apply integral_eq_zero_of_ae
  rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
  filter_upwards with x hx
  refine M_vanish a.flat.meas a.flat.alt ⟨hx.1,hx.2.trans_le (right_core a b)⟩
    (lt_of_lt_of_le ?_ hp)
  rw [u_edge]
  exact sub_lt_sub_right (show (x:ℝ)<edge g from hx.2) _

lemma low_small (a : Endpoint f g e X s m) (_b : Prefix f g h l p) (hp : rows g l < u g) :
    (∫ x in Low g, M g l x) ≤ (u g-rows g l)*M g l (edge g) := by
  have hg := a.flat.meas
  have ha := a.flat.alt
  have hm := fullRows_meas (central_bd hg l) (lowerCut g) (σ l)
  have he : F g l ⊆ Low g := by
    intro x hx
    refine ⟨hx.1.1,?_⟩
    have hh := (row_location hg ha hx).trans_lt hp
    rw [u_edge] at hh
    exact (sub_lt_sub_iff_right (q g)).mp hh
  have hh : (∫ x in Low g, M g l x) ≤
      ∫ x in Low g, (1-(F g l).indicator (1:I→ℝ) x)*M g l (edge g) := by
    refine setIntegral_mono_on (M_bd hg l).int.integrableOn
      ((((integrable_const 1).sub ((integrable_const 1).indicator hm)).mul_const _).integrableOn)
      measurableSet_Ioo ?_
    intro x hx
    by_cases h : x ∈ F g l
    · rw [indicator_of_mem h,Pi.one_apply,sub_self,zero_mul]
      exact (sub_eq_zero.mpr h.2.symm).le
    rw [indicator_of_notMem h,sub_zero,one_mul]
    exact M_inc hg ha l hx.2.le
  rw [integral_mul_const,integral_sub (integrable_const _) (Bounded.one.indicator hm).int.integrableOn,
    setIntegral_const,smul_eq_mul,mul_one,low_mass a.term.sel,integral_indicator_one hm,
    measureReal_def,Measure.restrict_apply hm,inter_eq_self_of_subset_left he] at hh
  exact hh

lemma missing_proportion (a : Endpoint f g e X s m) (b : Prefix f g h l p)
    (hp : rows g l < u g) :
    (t f-l)*dM g l ≤ (t f-l+(u g-rows g l))*(∫ x in High g l, M g l x) := by
  have hh : (∫ _ in High g l, M g l (edge g)) ≤ ∫ x in High g l, M g l x :=
    setIntegral_mono_on (integrable_const _) (M_bd a.flat.meas l).int.integrableOn measurableSet_Ioo
      fun _ hx => M_inc a.flat.meas a.flat.alt l hx.1.le
  rw [setIntegral_const,smul_eq_mul,high_mass a b] at hh
  have hz : (l:ℝ) ≤ t f := b.flat.trans a.firstLow_flat.leR
  rw [missing_split a b]
  linarith only [mul_le_mul_of_nonneg_left (low_small a b hp) (sub_nonneg.mpr hz),
    mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hp.le)]

#print axioms missing_proportion
end Colouring.Continuum.Strip
