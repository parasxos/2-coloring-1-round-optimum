module

public import StrictWeak

@[expose] public section


/-!
M06. Localize on tiny neighborhoods of an ordered pair. Pairs in a
test set cannot start at adjacent positions. Starts two positions
apart cost at most the square of the test measure.
-/

open MeasureTheory Set Filter
open scoped unitInterval Topology

noncomputable section
namespace Colouring.Continuum.PairStep

abbrev P := I × I
def Separate (S : Set P) : Prop := ∀ x y z : I, (x,y) ∈ S → (y,z) ∉ S

theorem ae_nonpos {G : P → ℝ} (hm : Measurable G) (hg : Integrable G volume)
    (h : ∀ S : Set P, MeasurableSet S → Separate S →
      (∫ p in S, G p) ≤ (volume.real S)^2) :
    ∀ᵐ p, G p ≤ 0 := by
  have hd : ∀ᵐ p : P, p.1 ≠ p.2 := by
    have hh : MeasurableSet {p : P | p.1 ≠ p.2} := (measurableSet_eq_fun measurable_fst measurable_snd).compl
    exact (Measure.ae_prod_iff_ae_ae hh).mpr (Eventually.of_forall fun x =>
      (volume.ae_ne x).mono fun _ he => ne_comm.mp he)
  have aux (q : ℚ) : ∀ᵐ p, 0 < (q:ℝ) → G p < q := by
    let A := {p | (q:ℝ) ≤ G p}
    have hA : MeasurableSet A := measurableSet_le measurable_const hm
    have ha : ∀ᵐ p ∂volume.restrict A, p ∈ (volume.restrict A).support := Measure.support_mem_ae
    rw [ae_restrict_iff' hA] at ha
    filter_upwards [hd,ha] with p hp ha
    intro hq
    by_contra! hbad
    obtain ⟨O,U,ho,hu,hx,hy,hdis⟩ := t2_separation hp
    have hn : volume ({p} : Set P) = 0 := by
      apply measure_mono_null (show ({p} : Set P) ⊆ ({p.1} : Set I) ×ˢ univ from
        singleton_subset_iff.mpr ⟨rfl,mem_univ _⟩)
      rw [Measure.volume_eq_prod,Measure.prod_prod,measure_singleton,zero_mul]
    obtain ⟨W,hw,hw',hw''⟩ := ({p} : Set P).exists_isOpen_lt_of_lt (μ := volume)
      (ENNReal.ofReal q) (by rw [hn]; exact ENNReal.ofReal_pos.mpr hq)
    let T := (O ×ˢ U) ∩ W
    let S := T ∩ A
    have ht : IsOpen T := (ho.prod hu).inter hw'
    have hS : MeasurableSet S := ht.measurableSet.inter hA
    have hp' : p ∈ T := ⟨⟨hx,hy⟩,hw (mem_singleton _)⟩
    have hs := (Measure.mem_support_iff_forall p).mp (ha hbad) T (ht.mem_nhds hp')
    rw [Measure.restrict_apply ht.measurableSet] at hs
    have hpS : 0 < volume.real S := ENNReal.toReal_pos hs.ne' (measure_ne_top _ _)
    have hsep : Separate S := fun _ _ _ a b => disjoint_left.mp hdis b.1.1.1 a.1.1.2
    have hlt : volume.real S < q := by
      have hh := (measure_mono (μ := volume) (show S ⊆ W from fun _ hx => hx.1.2)).trans_lt hw''
      have he := ENNReal.toReal_lt_toReal (measure_ne_top volume S) (ENNReal.ofReal_ne_top (r := (q:ℝ)))
      simpa [measureReal_def, ENNReal.toReal_ofReal hq.le] using he.mpr hh
    have hlow := setIntegral_mono_on (integrable_const (q:ℝ)) hg.integrableOn hS
      (fun p hp => show (q:ℝ) ≤ G p from hp.2)
    rw [setIntegral_const,smul_eq_mul] at hlow
    have HH := hlow.trans (h S hS hsep)
    nlinarith
  filter_upwards [ae_all_iff.mpr aux] with p hp
  by_contra! h'
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h'
  exact hq'.not_ge (hp q hq).le

end Colouring.Continuum.PairStep
#print axioms Colouring.Continuum.PairStep.ae_nonpos
