module

public import TreeScale

@[expose] public section


/-!
Test the incoming degree against an arbitrary measurable set of shared pairs.
For the exact optimum the test will be a superlevel set, but the transfer
identity does not require the test to be optimal.
-/

open MeasureTheory Set
open scoped unitInterval

noncomputable section
namespace Colouring.Tree

abbrev Pairs := Set (I × I)
def selected (f : Event) (A : Pairs) := f ∩ Prod.snd ⁻¹' A
def excess (u : ℝ) (f : Event) (A : Pairs) :=
  M (selected f A) - u * volume.real A

def sq (s : I) := seg s ×ˢ seg s
def wedge (b s : I) : Pairs := (sq s \ sq b) ∩ {p | p.2 < p.1}
def extendPairs {b : I} (hb : 0 < b) (s : I) (A : Pairs) :=
  (affine hb).pair.pull A ∪ wedge b s

variable {b s : I} {A : Pairs} {f : Event}

lemma selected_meas (hf : MeasurableSet f) (ha : MeasurableSet A) :
    MeasurableSet (selected f A) := hf.inter (ha.preimage measurable_snd)

lemma sq_meas (s : I) : MeasurableSet (sq s) := (seg_meas s).prod (seg_meas s)
lemma wedge_meas (b s : I) : MeasurableSet (wedge b s) :=
  ((sq_meas s).diff (sq_meas b)).inter (measurableSet_lt measurable_snd measurable_fst)

lemma pair_meas (hb : 0 < b) (s : I) (ha : MeasurableSet A) :
    MeasurableSet (extendPairs hb s A) :=
  ((affine hb).pair.pull_meas ha).union (wedge_meas b s)

lemma sq_mono (h : b ≤ s) : sq b ⊆ sq s :=
  fun _ x => ⟨⟨x.1.1,x.1.2.trans h⟩,x.2.1,x.2.2.trans h⟩

lemma pair_sub (hb : 0 < b) (h : b ≤ s) (A : Pairs) : extendPairs hb s A ⊆ sq s :=
  union_subset (fun _ x => sq_mono h x.2) (fun _ x => x.1.1)

lemma sq_len (s : I) : volume.real (sq s) = (s:ℝ)^2 := by
  rw [sq,vprod,seg_len,pow_two]

lemma wedge_len (h : b ≤ s) :
    volume.real (wedge b s) = ((s:ℝ)^2-(b:ℝ)^2)/2 := by
  have p : MeasurePreserving (Prod.swap : I × I → I × I) volume volume :=
    Measure.measurePreserving_swap
  have nt : ∀ᵐ x : I × I, x.1 ≠ x.2 := by
    rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae (p := fun x : I × I => x.1 ≠ x.2)
      (measurableSet_eq_fun measurable_fst measurable_snd).compl]
    filter_upwards with y
    rw [ae_iff]
    simp
  have hd : Disjoint (wedge b s) (Prod.swap ⁻¹' wedge b s) :=
    disjoint_left.2 fun x h k => lt_asymm (show x.2 < x.1 from h.2) k.2
  have he : wedge b s ∪ (Prod.swap ⁻¹' wedge b s) =ᵐ[volume] sq s \ sq b := by
    filter_upwards [nt] with x hx
    simp only [wedge, sq, mem_union, mem_preimage, mem_prod, Prod.fst_swap,
      Prod.snd_swap, mem_inter_iff, mem_sdiff, mem_ofPred_eq]
    grind
  have key := measureReal_congr he
  rw [measureReal_union hd ((wedge_meas b s).preimage p.measurable),
      p.measureReal_preimage (wedge_meas b s).nullMeasurableSet,
      measureReal_sdiff (sq_mono h) (sq_meas b),sq_len,sq_len] at key
  linarith

lemma pair_area (hb : 0 < b) (h : b ≤ s) (ha : MeasurableSet A) :
    volume.real (extendPairs hb s A) = (b:ℝ)^2*volume.real A + ((s:ℝ)^2-(b:ℝ)^2)/2 := by
  have hd : Disjoint ((affine hb).pair.pull A) (wedge b s) :=
    disjoint_left.2 fun _ h k => k.1.2 h.2
  rw [extendPairs, measureReal_union hd (wedge_meas b s), wedge_len h,
    Scale.measure_pull _ ha, show (affine hb).pair.w = (affine hb).w*(affine hb).w from rfl,
    affine_w, ← pow_two]

lemma selected_eq (hb : 0 < b) (s : I) (f : Event) (A : Pairs) :
    selected (embed hb s f) (extendPairs hb s A) = embed hb s (selected f A) := by
  ext ⟨x,y,z⟩
  have a : (affine hb).S = seg b := rfl
  simp only [selected, embed, erode, extendPairs, wedge, strip, sq, cube, Scale.pull,
    Scale.triple, Scale.pair, Scale.prod, mem_inter_iff, mem_union, mem_preimage,
    mem_sdiff, mem_prod, mem_ofPred_eq, Prod.map_apply, a, seg, mem_Ioc]
  grind

lemma excess_extend (hb : 0 < b) (h : b ≤ s) (hf : MeasurableSet f)
    (ha : MeasurableSet A) (τ u : ℝ) (hu : (b:ℝ)*τ = u) :
    excess u (embed hb s f) (extendPairs hb s A) =
      ((s:ℝ)^3-(b:ℝ)^3)/3-u*((s:ℝ)^2-(b:ℝ)^2)/2+(b:ℝ)^3*excess τ f A := by
  rw [excess, selected_eq, (embed_moments hb h (selected_meas hf ha)).2.2.1,
    pair_area hb h ha, excess, ← hu]
  ring

end Colouring.Tree
