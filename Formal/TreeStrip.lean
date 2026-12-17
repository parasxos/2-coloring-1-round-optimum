module

public import TreeJump

@[expose] public section


open MeasureTheory Set
open scoped unitInterval

noncomputable section
namespace Colouring.Tree

/-- On a diffuse strip accept exactly when the centre is the strict maximum. -/
def strip (a b : I) := (cube b \ cube a) ∩
    {x : Triple | x.1 < x.2.1} ∩ {x : Triple | x.2.2 < x.2.1}
def erode (a b : I) (f : Event) := f ∪ strip a b

variable {a b : I} {f : Event}

lemma strip_meas (a b : I) : MeasurableSet (strip a b) :=
  (((cube_meas b).diff (cube_meas a)).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))

lemma erode_meas (a b : I) (hf : MeasurableSet f) : MeasurableSet (erode a b f) :=
  hf.union (strip_meas a b)

lemma erode_sub (hab : a ≤ b) (hs : f ⊆ cube a) : erode a b f ⊆ cube b :=
  union_subset (hs.trans (cube_mono hab)) (fun _ hp => hp.1.1.1)

private def cyc (x : Triple) : Triple := (x.2.1, x.2.2, x.1)

private lemma cyc_pres : MeasurePreserving cyc volume volume := by
  have a : MeasurePreserving (fun x : Triple => (x.2,x.1)) volume volume :=
    Measure.measurePreserving_swap
  exact volume_preserving_prodAssoc.comp a

private lemma no_ties : ∀ᵐ x : Triple, x.2.1 ≠ x.2.2 := by
  rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae (p := fun x : Triple => x.2.1 ≠ x.2.2)
    (measurableSet_eq_fun (f := fun x : Triple => x.2.1) (g := fun x => x.2.2) (by fun_prop) (by fun_prop)).compl]
  filter_upwards with x
  rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae (p := fun x : I × I => x.1 ≠ x.2)
    (measurableSet_eq_fun (f := fun x : I × I => x.1) (g := fun x => x.2) (by fun_prop) (by fun_prop)).compl]
  filter_upwards with y
  rw [ae_iff]
  simp

lemma strip_M (hab : a ≤ b) : volume.real (strip a b) = ((b:ℝ)^3 - (a:ℝ)^3)/3 := by
  let A := strip a b
  let B := cyc ⁻¹' A
  let C := cyc ⁻¹' B
  have ha := strip_meas a b
  have hb : MeasurableSet B := ha.preimage cyc_pres.measurable
  have hc : MeasurableSet C := hb.preimage cyc_pres.measurable
  have eqb : volume.real B = volume.real A :=
    cyc_pres.measureReal_preimage ha.nullMeasurableSet
  have eqc : volume.real C = volume.real B :=
    cyc_pres.measureReal_preimage hb.nullMeasurableSet
  have d₁ : Disjoint A B :=
    disjoint_left.2 fun x p q => lt_asymm (show x.2.2 < x.2.1 from p.2) q.1.2
  have d₂ : Disjoint (A ∪ B) C := by
    refine disjoint_left.2 ?_
    rintro x (p|p) q
    · exact lt_asymm (show x.1 < x.2.1 from p.1.2) q.2
    · exact lt_asymm (show x.1 < x.2.2 from p.2) q.1.2
  have nt := cyc_pres.quasiMeasurePreserving.tendsto_ae.eventually no_ties
  have nt' := cyc_pres.quasiMeasurePreserving.tendsto_ae.eventually nt
  have eq : A ∪ B ∪ C =ᵐ[volume] cube b \ cube a := by
    filter_upwards [no_ties, nt, nt'] with x hx hy hz
    change (cyc x).2.1 ≠ (cyc x).2.2 at hy
    change (cyc (cyc x)).2.1 ≠ (cyc (cyc x)).2.2 at hz
    simp only [A, B, C, mem_union, mem_preimage, cyc, strip, mem_inter_iff, mem_ofPred_eq,
      mem_sdiff, cube, mem_prod] at hy hz ⊢
    grind
  have v := measureReal_congr eq
  rw [measureReal_union d₂ hc, measureReal_union d₁ hb, eqc, eqb,
    measureReal_sdiff (cube_mono hab) (cube_meas a), cube_len, cube_len] at v
  change volume.real A = _
  linarith

lemma erode_M (hab : a ≤ b) (hs : f ⊆ cube a) :
    M (erode a b f) = M f + ((b:ℝ)^3 - (a:ℝ)^3)/3 := by
  have hd : Disjoint f (strip a b) :=
    disjoint_left.2 fun _ hf hm => hm.1.1.2 (hs hf)
  rw [M, erode, measureReal_union hd (strip_meas a b), strip_M hab, M]

lemma erode_J (hs : f ⊆ cube a) : J (erode a b f) = J f := by
  have eq : both (erode a b f) = both f := by
    ext ⟨x,y,z,w⟩
    have h1 : (x,y,z) ∈ f → (x,y,z) ∈ cube a := fun h => hs h
    have h2 : (y,z,w) ∈ f → (y,z,w) ∈ cube a := fun h => hs h
    simp only [both, erode, strip, mem_union, mem_sdiff, mem_preimage, left,
      mem_inter_iff, cube, mem_prod, seg, mem_Ioc, mem_ofPred_eq] at h1 h2 ⊢
    grind
  rw [J, eq, J]

end Colouring.Tree
