module

public import TreeStrip

@[expose] public section


/-!
Affine transport for nested intervals. Both windows use the same coordinate
map, so the adjacent-one mass scales in dimension four.
-/
open MeasureTheory Set
open scoped unitInterval ENNReal

noncomputable section
namespace Colouring.Tree

structure Scale (α : Type) [MeasureSpace α] where
  S : Set α
  e : α → α
  w : ℝ
  hw : 0 ≤ w
  ms : MeasurableSet S
  pres : MeasurePreserving e (volume.restrict S) (ENNReal.ofReal w • volume)

namespace Scale
variable {α β : Type} [MeasureSpace α] [MeasureSpace β]

def prod [SFinite (volume : Measure α)] [SFinite (volume : Measure β)]
    (a : Scale α) (b : Scale β) : Scale (α × β) where
  S := a.S ×ˢ b.S
  e := Prod.map a.e b.e
  w := a.w*b.w
  hw := mul_nonneg a.hw b.hw
  ms := a.ms.prod b.ms
  pres := by
    have h := a.pres.prod b.pres
    rw [Measure.prod_restrict, Measure.prod_smul_left, Measure.prod_smul_right,
      smul_smul, ← ENNReal.ofReal_mul a.hw] at h
    exact h

def pull (a : Scale α) (f : Set α) := a.e ⁻¹' f ∩ a.S

lemma pull_meas (a : Scale α) {f : Set α} (hf : MeasurableSet f) :
    MeasurableSet (a.pull f) := (hf.preimage a.pres.measurable).inter a.ms

lemma measure_pull (a : Scale α) {f : Set α} (hf : MeasurableSet f) :
    volume.real (a.pull f) = a.w * volume.real f := by
  rw [pull, measureReal_def, ← Measure.restrict_apply (hf.preimage a.pres.measurable),
    a.pres.measure_preimage hf.nullMeasurableSet, Measure.smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal a.hw, measureReal_def]

def pair (a : Scale I) := a.prod a
def triple (a : Scale I) := a.prod a.pair
def quad (a : Scale I) := a.prod a.triple

lemma M_pull (a : Scale I) {f : Event} (hf : MeasurableSet f) :
    M (a.triple.pull f) = a.w^3*M f := by
  rw [M, a.triple.measure_pull hf, M, show a.triple.w = a.w*(a.w*a.w) from rfl]
  ring

lemma J_pull (a : Scale I) {f : Event} (hf : MeasurableSet f) :
    J (a.triple.pull f) = a.w^4*J f := by
  have he : both (a.triple.pull f) = a.quad.pull (both f) := by
    ext x
    simp only [both, triple, quad, pair, prod, pull, left, mem_inter_iff,
      mem_preimage, mem_prod, Prod.map_apply]
    tauto
  rw [J, he, a.quad.measure_pull (both_meas hf), J,
    show a.quad.w = a.w*(a.w*(a.w*a.w)) from rfl]
  ring
end Scale

variable {a b s : I}

def norm (a b : I) (x : I) : I :=
  ⟨max 0 (min 1 (((x:ℝ)-a)/(b-a))), le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩

lemma norm_meas (a b : I) : Measurable (norm a b) := by
  unfold norm
  fun_prop

lemma norm_val (hab : a < b) {x : I} (hx : x ∈ Ioc a b) :
    (norm a b x:ℝ) = ((x:ℝ)-a)/(b-a) := by
  have hp : 0 < (b:ℝ)-a := sub_pos.mpr hab
  have h₁ : 0 ≤ ((x:ℝ)-a)/(b-a) := div_nonneg (sub_nonneg.mpr hx.1.le) hp.le
  have h₂ : ((x:ℝ)-a)/(b-a) ≤ 1 := (div_le_one hp).mpr (by linarith [show (x:ℝ) ≤ b from hx.2])
  exact (congrArg (max 0) (min_eq_right h₂)).trans (max_eq_right h₁)

def expand (hab : a < b) (x : I) : I :=
  ⟨a + ((b:ℝ)-a)*x, add_nonneg a.2.1 (mul_nonneg (sub_nonneg.mpr hab.le) x.2.1),
    by
      have h := mul_le_mul_of_nonneg_left x.2.2 (sub_nonneg.mpr (show (a:ℝ) ≤ b from hab.le))
      linarith [b.2.2]⟩

lemma expand_meas (hab : a < b) : Measurable (expand hab) := by
  unfold expand
  fun_prop

lemma expand_norm (hab : a < b) {x : I} (hx : x ∈ Ioc a b) :
    expand hab (norm a b x) = x := by
  apply Subtype.ext
  change (a:ℝ) + ((b:ℝ)-a)*(norm a b x:ℝ) = x
  rw [norm_val hab hx, mul_div_cancel₀ _ (sub_pos.mpr (show (a:ℝ) < b from hab)).ne']
  ring

def affine (hab : a < b) : Scale I where
  S := Ioc a b
  e := norm a b
  w := (b:ℝ)-a
  hw := sub_nonneg.mpr hab.le
  ms := measurableSet_Ioc
  pres := by
    refine ⟨norm_meas a b, Measure.ext_of_Iic _ _ ?_⟩
    intro y
    have hp : 0 < (b:ℝ)-a := sub_pos.mpr hab
    have he : norm a b ⁻¹' Iic y ∩ Ioc a b = Ioc a (expand hab y) := by
      ext x
      have hy : expand hab y ≤ b := by
        change (a:ℝ) + ((b:ℝ)-a)*y ≤ b
        linarith [mul_le_mul_of_nonneg_left y.2.2 hp.le]
      have key (hx : x ∈ Ioc a b) : norm a b x ≤ y ↔ x ≤ expand hab y := by
        change (norm a b x:ℝ) ≤ y ↔ (x:ℝ) ≤ a + ((b:ℝ)-a)*y
        rw [norm_val hab hx, div_le_iff₀ hp]
        constructor <;> intro H <;> linarith
      exact ⟨fun h => ⟨h.2.1,(key h.2).mp h.1⟩, fun h =>
        have hx : x ∈ Ioc a b := ⟨h.1,h.2.trans hy⟩
        ⟨(key hx).mpr h.2,hx⟩⟩
    rw [Measure.map_apply (norm_meas a b) measurableSet_Iic, Measure.restrict_apply
      (measurableSet_Iic.preimage (norm_meas a b)), he, Measure.smul_apply, smul_eq_mul,
      unitInterval.volume_Ioc, unitInterval.volume_Iic, ← ENNReal.ofReal_mul hp.le]
    congr 1
    change (a:ℝ) + ((b:ℝ)-a)*y - a = _
    ring

lemma affine_w (hb : 0 < b) : (affine hb).w = b := sub_zero _

def embed (hb : 0 < b) (s : I) (f : Event) :=
  erode b s ((affine hb).triple.pull f)

theorem embed_moments (hb : 0 < b) (hbs : b ≤ s) {f : Event} (hf : MeasurableSet f) :
    MeasurableSet (embed hb s f) ∧ embed hb s f ⊆ cube s ∧
    M (embed hb s f) = (b:ℝ)^3 * M f + ((s:ℝ)^3-(b:ℝ)^3)/3 ∧
    J (embed hb s f) = (b:ℝ)^4 * J f := by
  have hs : (affine hb).triple.pull f ⊆ cube b := inter_subset_right
  refine ⟨erode_meas _ _ ((affine hb).triple.pull_meas hf), erode_sub hbs hs, ?_, ?_⟩
  · rw [embed, erode_M hbs hs, Scale.M_pull _ hf, affine_w]
  · rw [embed, erode_J hs, Scale.J_pull _ hf, affine_w]

theorem extension (hb : 0 < b) (hbs : b ≤ s) {f : Event} (hf : MeasurableSet f) :
    ∃ g : Event, MeasurableSet g ∧ g ⊆ cube s ∧
      M g = (b:ℝ)^3 * M f + ((s:ℝ)^3-(b:ℝ)^3)/3 ∧ J g = (b:ℝ)^4 * J f :=
  ⟨_,embed_moments hb hbs hf⟩

theorem unscale {t : I} (ht : t < 1) {f : Event} (hf : MeasurableSet f)
    (hs : f ⊆ Ioc t 1 ×ˢ Ioc t 1 ×ˢ Ioc t 1) :
    ∃ g : Event, MeasurableSet g ∧ M f = (1-(t:ℝ))^3 * M g ∧ J f = (1-(t:ℝ))^4 * J g := by
  let e := expand ht
  let g := Prod.map e (Prod.map e e) ⁻¹' f
  have he := expand_meas ht
  have hg : MeasurableSet g := hf.preimage (he.prodMap (he.prodMap he))
  have key : (affine ht).triple.pull g = f := by
    ext x
    have eq (h : x ∈ Ioc t 1 ×ˢ Ioc t 1 ×ˢ Ioc t 1) :
        (affine ht).triple.e x ∈ g ↔ x ∈ f := by
      change (expand ht (norm t 1 x.1), expand ht (norm t 1 x.2.1),
        expand ht (norm t 1 x.2.2)) ∈ f ↔ x ∈ f
      rw [expand_norm ht h.1, expand_norm ht h.2.1, expand_norm ht h.2.2]
    exact ⟨fun h => (eq h.2).mp h.1,fun h => ⟨(eq (hs h)).mpr h,hs h⟩⟩
  refine ⟨g,hg,?_,?_⟩
  · exact (congrArg M key.symm).trans ((affine ht).M_pull hg)
  · exact (congrArg J key.symm).trans ((affine ht).J_pull hg)

end Colouring.Tree

#print axioms Colouring.Tree.extension
#print axioms Colouring.Tree.unscale
