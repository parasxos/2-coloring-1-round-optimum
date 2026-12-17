module

public import LowTrace

@[expose] public section


/-! P12. The concentrated rules are ordered after identifying the
support of their center bits. Their common mean forces equality. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.FlatLow

variable {f g : Rule} {s i j : I}

lemma ordered_eq (hf : Measurable f) (hg : Measurable g) (he : mean f = mean g)
    (h : ∀ᵐ p, f p = true → g p = true) : f =ᵐ[volume] g := by
  have hn : 0 ≤ᵐ[volume] diff f g := by
    filter_upwards [h] with p hp
    change 0 ≤ diff f g p
    simp only [diff,bit]
    split_ifs <;> first | norm_num; done | grind
  have hi : Integrable (diff f g) volume := Integrable.of_bound (meas_diff hf hg).aestronglyMeasurable 1
    (Eventually.of_forall (norm_diff f g))
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp
    (by rw [mean_change hf hg,he,sub_self])
  filter_upwards [hz] with p hp
  change bit (g p) - bit (f p) = 0 at hp
  cases h₁ : f p <;> cases h₂ : g p <;> simp_all only [bit,Bool.false_eq_true,
    ite_false,ite_true,sub_zero,zero_sub,neg_eq_zero,one_ne_zero]

def Good (f : Rule) (s i : I) := 0 < i ∧ i < s ∧ point (test f s i) = point f

variable (h : FlatLow f s)
include h

theorem low_center (hi : Good f s i) :
    ∀ᵐ p : T, p.2.1 < s → (test f s i p = true ↔ 0 < threshold f (p.1,p.2.2)) := by
  have opt : Minimal 0 (test f s i) := by
    unfold Minimal
    rw [hi.2.2,show mean (test f s i) = mean f from congrArg Prod.snd hi.2.2]
    exact h.opt
  have mp : MeasurePreserving (fun p : T => (p.1,p.2.2)) volume volume :=
    (MeasurePreserving.id volume).prod measurePreserving_snd
  filter_upwards [mp.quasiMeasurePreserving.ae (h.positive hi.1 hi.2.1 opt)] with p hp
  intro hb
  rw [← hp]
  constructor
  · intro hm
    have hh : test f s i (p.1,i,p.2.2) = true := by
      simpa only [test,plug,hb,hi.2.1,and_self,ite_true] using hm
    exact threshold_pos (test_alt h.alt _ _) hi.1 hh
  intro hm
  obtain ⟨y,hy,hy'⟩ := exists_between (lt_min h.pos hm)
  have he := bit_of_lt (test_alt h.alt s i) (lt_min_iff.mp hy').2
  simpa only [test,plug,hb,(lt_min_iff.mp hy').1,hi.2.1,and_self,ite_true] using he

theorem ordered_test (hi : Good f s i) (hj : Good f s j) (hij : i ≤ j) :
    test f s i =ᵐ[volume] test f s j := by
  apply ordered_eq (test_meas h.meas _ _) (test_meas h.meas _ _)
    (congrArg Prod.snd (hi.2.2.trans hj.2.2.symm))
  have hl (x : I) : plug s i x ≤ plug s j x := by
    simp only [plug,hi.2.1,hj.2.1,true_and]; split <;> first | assumption | exact le_rfl
  filter_upwards [h.low_center hi,h.low_center hj] with p hp hp'
  by_cases k : p.2.1 < s
  · exact (hp' k).mpr ∘ (hp k).mp
  apply Bool.le_iff_imp.mp
  apply h.alt (hl p.1) _ (hl p.2.2)
  simp [plug,k]

theorem same_test (ht : lowerCut (flipOuter f) ≤ lowerCut f) (hi : Good f s i) :
    f =ᵐ[volume] test f s i := by
  have he : ∀ᵐ p : T, ∀ᵐ j : I, j < s → test f s j p = test f s i p := by
    have hm : MeasurableSet {x : I × T | x.1 < s → test f s x.1 x.2 = test f s i x.2} := by
      simp only [imp_iff_not_or]
      exact (measurableSet_lt (α:=I) measurable_fst measurable_const).compl.union
        (measurableSet_eq_fun (test_fun h.meas measurable_fst measurable_snd)
          ((test_meas h.meas _ _).comp measurable_snd))
    apply (Measure.ae_ae_comm hm).mp
    filter_upwards [h.test_min ht,volume.ae_ne (0:I)] with j hj hj'
    by_cases k : j < s
    · have h₀ : Good f s j := ⟨lt_of_le_of_ne j.2.1 hj'.symm,k,hj⟩
      have he : test f s j =ᵐ[volume] test f s i := by
        rcases le_total j i with l|l
        · exact h.ordered_test h₀ hi l
        exact (h.ordered_test hi h₀ l).symm
      exact he.mono fun _ hx _ => hx
    exact Eventually.of_forall fun _ h' => (k h').elim
  apply ordered_eq h.meas (test_meas h.meas _ _) (congrArg Prod.snd hi.2.2.symm)
  have mp : MeasurePreserving (fun p : T => p.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  filter_upwards [he,h.low_center hi,mp.quasiMeasurePreserving.ae (volume.ae_ne (0:I))]
    with p hp hc hn
  intro hb
  by_cases k : p.2.1 < s
  · exact (hc k).mpr (threshold_pos h.alt (lt_of_le_of_ne p.2.1.2.1 hn.symm) hb)
  let c (x : I) := if x < s then x else 0
  have cl (x : I) : c x < s := by unfold c; split; assumption; exact h.pos
  let r := max (c p.1) (c p.2.2)
  obtain ⟨j,hj,hj',hu⟩ := regular_between r.2.1
    (show (r:ℝ) < s from max_lt (cl _) (cl _)) s.2.2 hp
  have hh (x : I) (hx : c x ≤ r) : x ≤ plug s j x := by
    unfold plug; split
    · rename_i h'
      exact (show x = c x from (ite_eq_left h'.2).symm).trans_le
        (hx.trans (show r ≤ j from hj.le))
    exact le_rfl
  rw [← hu hj']
  exact Bool.le_iff_imp.mp (h.alt (hh p.1 (le_max_left _ _))
    (show plug s j p.2.1 ≤ p.2.1 by simp [plug,k]) (hh p.2.2 (le_max_right _ _))) hb

#print axioms same_test
end Colouring.Continuum.FlatLow
