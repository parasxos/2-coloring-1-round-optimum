module

public import Rearrange

@[expose] public section


/-!
Almost-everywhere sequential compactness of alternating Boolean rules.
First take a subsequence on a countable dense grid. On each coordinate
line this leaves at most one possible point of nonconvergence. Extend
one coordinate at a time, keeping a countable grid on the others.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped unitInterval Topology

noncomputable section
namespace Colouring.Continuum

private def stable (s : ℕ → Bool) : Prop := ∃ c : Bool, ∀ᶠ n in atTop, s n = c

private lemma eventually_meas {X : Type} [MeasurableSpace X] {f : ℕ → X → Bool}
    (hf : ∀ n, Measurable (f n)) (c : Bool) :
    MeasurableSet {x | ∀ᶠ n in atTop, f n x = c} := by
  simp only [eventually_atTop, ofPred_exists, ofPred_forall]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => measurableSet_eq_fun (hf n) measurable_const

private lemma stable_meas {X : Type} [MeasurableSpace X] {f : ℕ → X → Bool}
    (hf : ∀ n, Measurable (f n)) :
    MeasurableSet {x | stable fun n => f n x} := by
  simp only [stable, ofPred_exists]
  exact MeasurableSet.iUnion (eventually_meas hf)

private lemma sandwich {l m u : ℕ → Bool} (hl : ∀ n, l n ≤ m n) (hu : ∀ n, m n ≤ u n)
    (h : stable m) : stable l ∨ stable u := by
  obtain ⟨(_|_),h⟩ := h
  · exact Or.inl ⟨false,h.mono fun n hn => bot_unique ((hl n).trans hn.le)⟩
  · exact Or.inr ⟨true,h.mono fun n hn => Bool.le_iff_imp.mp (hu n) hn⟩

private abbrev d := denseSeq I

private lemma extend_line (f : ℕ → I → Bool)
    (hm : (∀ n, Monotone (f n)) ∨ (∀ n, Antitone (f n)))
    (hs : ∀ i, stable fun n => f n (d i)) : ∀ᵐ x : I, stable fun n => f n x := by
  have pair {x y : I} (h : x < y) : stable (fun n => f n x) ∨ stable (fun n => f n y) := by
    have hd : Dense (range d) := denseRange_denseSeq I
    obtain ⟨z,⟨j,rfl⟩,hx,hy⟩ := hd.exists_between h
    rcases hm with hm|hm
    · exact sandwich (fun n => hm n hx.le) (fun n => hm n hy.le) (hs j)
    · exact (sandwich (fun n => hm n hy.le) (fun n => hm n hx.le) (hs j)).symm
  rw [ae_iff]
  apply Set.Subsingleton.measure_zero
  intro x hx y hy
  rcases lt_trichotomy x y with h|h|h
  · exact False.elim (hy ((pair h).resolve_left hx))
  · exact h
  · exact False.elim (hx ((pair h).resolve_left hy))

private lemma extend_grid (f : ℕ → Rule) (hf : ∀ n, Measurable (f n))
    (ha : ∀ n, Alternating (f n))
    (h : ∀ i j k, stable fun n => f n (d i,d j,d k)) :
    ∀ᵐ x : I × I × I, stable fun n => f n x := by
  have h₁ : ∀ᵐ x : I, ∀ j k, stable fun n => f n (x,d j,d k) := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => ?_
    exact extend_line (fun n x => f n (x,d j,d k))
      (Or.inl fun n _ _ hxy => ha n hxy le_rfl le_rfl) (fun i => h i j k)
  rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae (stable_meas hf)]
  filter_upwards [h₁] with x hx
  have h₂ : ∀ᵐ y : I, ∀ k, stable fun n => f n (x,y,d k) := by
    refine ae_all_iff.mpr fun k => ?_
    exact extend_line (fun n y => f n (x,y,d k))
      (Or.inr fun n _ _ hyz => ha n le_rfl hyz le_rfl) (fun j => hx j k)
  have hm : ∀ n, Measurable (fun p : I × I => f n (x,p)) :=
    fun n => (hf n).comp (show Measurable (fun p : I × I => (x,p)) by fun_prop)
  rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae (stable_meas hm)]
  filter_upwards [h₂] with y hy
  exact extend_line (fun n z => f n (x,y,z))
    (Or.inl fun n _ _ hzw => ha n le_rfl le_rfl hzw) hy

/-- An alternating sequence has an alternating Borel limit on a subsequence.
The pointwise liminf keeps the order even on exceptional triples. -/
theorem compact (f : ℕ → Rule) (hf : ∀ n, Measurable (f n)) (ha : ∀ n, Alternating (f n)) :
    ∃ (φ : ℕ → ℕ) (g : Rule), StrictMono φ ∧ Measurable g ∧ Alternating g ∧
      ∀ᵐ x : I × I × I, ∀ᶠ n in atTop, f (φ n) x = g x := by
  classical
  let grid (n : ℕ) (p : ℕ × ℕ × ℕ) := f n (d p.1,d p.2.1,d p.2.2)
  obtain ⟨s,φ,hφ,hs⟩ := CompactSpace.tendsto_subseq grid
  let g : Rule := fun x => if ∀ᶠ n in atTop, f (φ n) x = true then true else false
  refine ⟨φ,g,hφ,Measurable.ite (eventually_meas (fun n => hf (φ n)) true)
      measurable_const measurable_const,?_,?_⟩
  · intro a b c x y z ha' hb' hc'
    rw [Bool.le_iff_imp]
    simp only [g, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not]
    exact fun h => h.mono fun n hn => Bool.le_iff_imp.mp (ha (φ n) ha' hb' hc') hn
  · have hgrid : ∀ i j k, stable fun n => f (φ n) (d i,d j,d k) := by
      intro i j k
      have ht := tendsto_pi_nhds.mp hs (i,j,k)
      rw [nhds_discrete, tendsto_pure] at ht
      exact ⟨_,ht⟩
    filter_upwards [extend_grid (fun n => f (φ n)) (fun n => hf (φ n))
      (fun n => ha (φ n)) hgrid] with x hx
    obtain ⟨(_|_),hc⟩ := hx
    · have h : ¬ ∀ᶠ n in atTop, f (φ n) x = true := by
        intro he
        obtain ⟨n,hn,hn'⟩ := (hc.and he).exists
        exact Bool.false_ne_true (hn.symm.trans hn')
      simpa only [g,ite_eq_right h] using hc
    · simpa only [g,ite_eq_left hc] using hc

end Colouring.Continuum
#print axioms Colouring.Continuum.compact
