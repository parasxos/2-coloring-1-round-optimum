module

public import StrictKernelFinal

@[expose] public section


/-! Probability laws on arbitrary measurable subintervals and the
two-slot payoff. No atomic diagonal values are used. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Hessian

open Collapse
variable {f : Rule} {g h k : I → ℝ} {S T : Set I}

def pair (f : Rule) (g h : I → ℝ) :=
  ∫ p : I × I, g p.1 * h p.2 * kernel f p.1 p.2

lemma dir (hg : Bounded g) : Tree.Direction g := ⟨hg.meas,hg.bound⟩

lemma pair_int (hf : Measurable f) (hg : Bounded g) (hh : Bounded h) :
    Integrable (fun p : I × I => g p.1 * h p.2 * kernel f p.1 p.2) volume :=
  (((hg.comp measurable_fst).mul (hh.comp measurable_snd)).mul (kernel_bd hf)).int

lemma pair_sub_left (hf : Measurable f) (hg : Bounded g) (hh : Bounded h) (hk : Bounded k) :
    pair f (g-h) k = pair f g k - pair f h k := by
  unfold pair
  rw [← integral_sub (pair_int hf hg hk) (pair_int hf hh hk)]
  simp only [Pi.sub_apply,sub_mul]

lemma pair_add_right (hf : Measurable f) (hg : Bounded g) (hh : Bounded h) (hk : Bounded k) :
    pair f g (h+k) = pair f g h + pair f g k := by
  unfold pair
  rw [← integral_add (pair_int hf hg hh) (pair_int hf hg hk)]
  simp only [Pi.add_apply,mul_add,add_mul]

lemma pair_sub_right (hf : Measurable f) (hg : Bounded g) (hh : Bounded h) (hk : Bounded k) :
    pair f g (h-k) = pair f g h - pair f g k := by
  unfold pair
  rw [← integral_sub (pair_int hf hg hh) (pair_int hf hg hk)]
  simp only [Pi.sub_apply,mul_sub,sub_mul]

lemma pair_symm (f : Rule) (g h : I → ℝ) : pair f g h = pair f h g := by
  unfold pair
  rw [Measure.volume_eq_prod,← integral_prod_swap]
  apply integral_congr_ae
  filter_upwards with p
  simp only [Prod.swap,kernel]
  ring

lemma law_weighted_int (hg : Bounded g) (hh : Integrable h volume) :
    Integrable (fun x => g x * h x) volume := by
  obtain ⟨b,hb⟩ := hg.bound
  exact hh.bdd_mul hg.meas.aestronglyMeasurable (c:=b)
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hb x))

def avg (g h : I → ℝ) := ∫ x, g x * h x

lemma avg_const (g : I → ℝ) (c : ℝ) : avg g (fun _ => c) = (∫ x, g x)*c :=
  integral_mul_const ..

lemma avg_add {a b : I → ℝ} (hg : Bounded g) (ha : Integrable a volume)
    (hb : Integrable b volume) : avg g (fun x => a x+b x) = avg g a+avg g b := by
  unfold avg
  simp only [mul_add]
  rw [integral_add (law_weighted_int hg ha) (law_weighted_int hg hb)]

lemma avg_sub {a b : I → ℝ} (hg : Bounded g) (ha : Integrable a volume)
    (hb : Integrable b volume) : avg g (fun x => a x-b x) = avg g a-avg g b := by
  unfold avg
  simp only [mul_sub]
  rw [integral_sub (law_weighted_int hg ha) (law_weighted_int hg hb)]

lemma avg_smul (g a : I → ℝ) (c : ℝ) : avg g (fun x => c*a x) = c*avg g a := by
  unfold avg
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

lemma separable {a b : I → ℝ} (hg : Bounded g) (hh : Bounded h)
    (ha : Integrable a volume) (hb : Integrable b volume) :
    (∫ p : I × I, g p.1*h p.2*(a p.1+b p.2)) =
      avg g a*(∫ x, h x)+(∫ x, g x)*avg h b := by
  have he : (fun p : I × I => g p.1*h p.2*(a p.1+b p.2)) =
      fun p => (g p.1*a p.1)*h p.2+g p.1*(h p.2*b p.2) := by funext p; ring
  rw [he,Measure.volume_eq_prod,integral_add ((law_weighted_int hg ha).mul_prod hh.int)
    (hg.int.mul_prod (law_weighted_int hh hb)),integral_prod_mul (fun x => g x*a x) h,
    integral_prod_mul g (fun x => h x*b x)]
  rfl

structure Law (S : Set I) (g : I → ℝ) : Prop where
  bd : Bounded g
  pos : ∀ x, 0 ≤ g x
  total : (∫ x, g x) = 1
  supp : ∀ x, x ∉ S → g x = 0

def uniform (S : Set I) : I → ℝ := S.indicator (fun _ => (volume.real S)⁻¹)

theorem uniform_law {U : Set I} (hm : MeasurableSet U) (hp : 0 < volume.real U)
    (hs : U ⊆ S) : Law S (uniform U) := by
  refine ⟨(Bounded.const _).indicator hm,fun x => indicator_nonneg (fun _ _ => by positivity) x,
    ?_,fun x hx => indicator_of_notMem (fun hy => hx (hs hy)) _⟩
  rw [uniform,integral_indicator hm,setIntegral_const,smul_eq_mul,mul_inv_cancel₀ hp.ne']

theorem interval_law {a b : I} (h : a < b) (hs : Ioo a b ⊆ S) :
    Law S (uniform (Ioo a b)) :=
  uniform_law measurableSet_Ioo (by rw [massIoo h.le]; exact sub_pos.mpr h) hs

theorem Law.le_avg {a : I → ℝ} {c : ℝ} (hg : Law S g) (ha : Integrable a volume)
    (h : ∀ᵐ x, x ∈ S → c ≤ a x) : c ≤ avg g a := by
  rw [← one_mul c,← hg.total,← avg_const]
  refine integral_mono_ae (law_weighted_int hg.bd (integrable_const _)) (law_weighted_int hg.bd ha) ?_
  filter_upwards [h] with x hx
  by_cases hs : x ∈ S
  · exact mul_le_mul_of_nonneg_left (hx hs) (hg.pos x)
  simp [hg.supp x hs]

theorem Law.avg_le {a : I → ℝ} {c : ℝ} (hg : Law S g) (ha : Integrable a volume)
    (h : ∀ᵐ x, x ∈ S → a x ≤ c) : avg g a ≤ c := by
  rw [← one_mul c,← hg.total,← avg_const]
  refine integral_mono_ae (law_weighted_int hg.bd ha) (law_weighted_int hg.bd (integrable_const _)) ?_
  filter_upwards [h] with x hx
  by_cases hs : x ∈ S
  · exact mul_le_mul_of_nonneg_left (hx hs) (hg.pos x)
  simp [hg.supp x hs]

lemma Law.compare {F G : I × I → ℝ} (hg : Law S g) (hh : Law T h)
    (hF : Integrable F volume) (hG : Integrable G volume)
    (he : ∀ᵐ p:I×I, p.1 ∈ S → p.2 ∈ T → F p ≤ G p) :
    (∫ p : I × I, g p.1*h p.2*F p) ≤ (∫ p : I × I, g p.1*h p.2*G p) := by
  have w := (hg.bd.comp (measurable_fst (β:=I))).mul (hh.bd.comp measurable_snd)
  obtain ⟨b,hb⟩ := w.bound
  have wm := w.meas.aestronglyMeasurable (μ:=volume)
  have wb := Eventually.of_forall (f:=ae (volume : Measure (I × I)))
    (fun p => (Real.norm_eq_abs _).trans_le (hb p))
  refine integral_mono_ae (hF.bdd_mul wm wb) (hG.bdd_mul wm wb) ?_
  filter_upwards [he] with p hp
  by_cases hs : p.1 ∈ S
  · by_cases ht : p.2 ∈ T
    · exact mul_le_mul_of_nonneg_left (hp hs ht) (mul_nonneg (hg.pos _) (hh.pos _))
    simp [hh.supp p.2 ht]
  simp [hg.supp p.1 hs]

lemma pair_le {a b : I → ℝ} (hf : Measurable f) (hg : Law S g) (hh : Law T h)
    (ha : Integrable a volume) (hb : Integrable b volume)
    (he : ∀ᵐ p:I×I, p.1 ∈ S → p.2 ∈ T → kernel f p.1 p.2 ≤ a p.1+b p.2) :
    pair f g h ≤ avg g a + avg h b := by
  have h' := hg.compare hh (kernel_int hf)
    (G:=fun p => a p.1+b p.2) ((ha.comp_fst volume).add (hb.comp_snd volume)) he
  rw [separable hg.bd hh.bd ha hb,hg.total,hh.total,one_mul,mul_one] at h'
  exact h'

lemma pair_ge {a b : I → ℝ} (hf : Measurable f) (hg : Law S g) (hh : Law T h)
    (ha : Integrable a volume) (hb : Integrable b volume)
    (he : ∀ᵐ p:I×I, p.1 ∈ S → p.2 ∈ T → a p.1+b p.2 ≤ kernel f p.1 p.2) :
    avg g a + avg h b ≤ pair f g h := by
  have h' := hg.compare hh (F:=fun p => a p.1+b p.2)
    ((ha.comp_fst volume).add (hb.comp_snd volume)) (kernel_int hf) he
  rw [separable hg.bd hh.bd ha hb,hg.total,hh.total,one_mul,mul_one] at h'
  exact h'

end Colouring.Continuum.Hessian
