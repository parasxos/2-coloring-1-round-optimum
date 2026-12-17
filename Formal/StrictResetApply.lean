module

public import StrictResetPrice

@[expose] public section


/-! A09. A family of ordered pairs with common incident prices can
be reset simultaneously to the same limiting actions, with no change
to the optimum. The near-minimal incoming mass suffices by itself. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.ResetData
open PairStep Hessian
variable {g : Rule} {Y Z J : Set I} {r t : I}

def allAbove (r : I) := trial inward (fun _ => Ioi r)
def addAbove (t : I) := trial outward (fun _ => Ioi t)

lemma all_meas (r : I) : Measurable (allAbove r) :=
  trial_meas _ (measurableSet_Ioi.preimage measurable_snd)
lemma add_meas (t : I) : Measurable (addAbove t) :=
  trial_meas _ (measurableSet_Ioi.preimage measurable_snd)

lemma decide_all (r : I) : allAbove r = fun p => decide (r<p.1) := by
  funext p
  change (if p.1∈Ioi r then true else false) = _
  by_cases h : r<p.1 <;> simp [h]
lemma decide_add (t : I) : addAbove t = fun p => decide (t<p.2.2) := by
  funext p
  change (if p.2.2∈Ioi t then true else false) = _
  by_cases h : t<p.2.2 <;> simp [h]

lemma nonneg (a : ResetData g Y Z J r t) :
    ∀ᵐ p:I×I, p.1 ∈ Y → p.2 ∈ Z → 0 ≤ PairStep.gain 0 g (allAbove r) (addAbove t) p := by
  have pm : MeasurableSet {p:I×I | p.1 ∈ Y → p.2 ∈ Z →
      0 ≤ PairStep.gain 0 g (allAbove r) (addAbove t) p} := by
    simp only [imp_iff_not_or]
    exact (a.my.preimage measurable_fst).compl.union
      ((a.mz.preimage measurable_snd).compl.union
        (measurableSet_le measurable_const (gain_meas _ a.meas (all_meas _) (add_meas _))))
  have mp : MeasurePreserving (Prod.swap : I×I → I×I) volume volume :=
    Measure.measurePreserving_swap
  have hh := a.actions
  have hh' := mp.quasiMeasurePreserving.ae hh
  rw [Measure.volume_eq_prod] at hh hh'
  obtain ⟨n,hn⟩ := a.price
  rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae pm]
  filter_upwards [hn,Measure.ae_ae_of_ae_prod hh] with i hi hi'
  have he := response a.meas a.opt (fun p => inc g i p.2) (fun p => outSet g i p.2)
    ((event_meas a.meas).preimage (measurable_snd.prodMk
      (measurable_const.prodMk measurable_fst.snd)))
    ((event_meas a.meas).preimage (measurable_const.prodMk
      (measurable_fst.snd.prodMk measurable_snd)))
  have he' := mp.quasiMeasurePreserving.ae he
  rw [Measure.volume_eq_prod] at he'
  filter_upwards [hi',a.approach,a.out,Measure.ae_ae_of_ae_prod he',
    Measure.ae_ae_of_ae_prod hh'] with j hj ha hd hj' hj'' hy hz
  rw [allAbove,addAbove,gain_eq a.meas measurableSet_Ioi measurableSet_Ioi]
  have h₀ := (hj hy hz).1
  by_contra! h
  have he₀ : 0 < K g i j - pay g i j (Ioi r) (Ioi t) :=
    sub_pos.mpr (sub_neg.mp h)
  obtain ⟨y,hy',⟨h₁,h₂,h₃⟩,h₄⟩ := ha hz _ he₀ _ (hj'.and (hj''.and hn))
  have h₅ : ∀ᵐ x, x ∈ J → N g x i = N g x y := by
    filter_upwards [hi hy,h₃ hy'] with x hx hx' hJ
    exact (hx hJ).trans (hx' hJ).symm
  have h₆ := approximate a.meas (h₂ hy' hz).1 (h₂ hy' hz).2 (hd hz)
  have h₇ := price_transfer (t:=t) a.meas h₀ h₅
  change pay g y j (inc g i j) (outSet g i j) ≤ K g y j at h₁
  linarith! only [h₁,h₄,h₆,h₇]

theorem apply (a : ResetData g Y Z J r t) :
    Measurable (rule g Y Z r t) ∧ Optimal 0 (rule g Y Z r t) := by
  rw [rule,← decide_all,← decide_add]
  refine ⟨patch_meas (a.my.prod a.mz) a.meas (all_meas _) (add_meas _),
    patch_optimal a.meas a.opt (all_meas _) (add_meas _) a.my a.mz a.sep ?_ a.nonneg⟩
  filter_upwards [a.edge] with p hp hi hj hk
  rw [decide_add]
  exact Bool.eq_iff_iff.mpr (by simp [hp hi hj hk])

#print axioms apply
end Colouring.Continuum.ResetData
