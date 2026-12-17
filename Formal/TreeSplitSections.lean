module

public import TreeSplitData

@[expose] public section


/-! A09. On the changed pairs the two neighbouring prices see only
the upper interval and the unchanged exterior traces. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip.Split
open ZPlateau Colouring.Tree
open Collapse (Bounded bbits)

variable {f g h k : Rule} {e X s m l β r d : I} {w : I → ℝ} {Y Z : Set I}

private lemma price (ha : Alternating g) (hw : Bounded w) (x : I) (R : I → T)
    (he : ∀ᵐ z, (lowerCut g < z → h (R z) = true) ∧
      (z < lowerCut g → (h (R z) = true ↔ x < upperTrace g z))) :
    (∫ z, w z*bits h (R z)) = upper g w+tail g w x := by
  let S := {z | x < upperTrace g z}
  have hm : MeasurableSet S := measurableSet_lt measurable_const (upperTrace_mono ha).measurable
  have ht : tail g w x = ∫ z in Iio (lowerCut g), S.indicator w z := by
    apply setIntegral_congr_fun measurableSet_Iio
    intro z _
    simp [S,indicator]
  rw [upper,ht,← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Iio,
    ← integral_add (hw.int.indicator measurableSet_Ioi)
      ((hw.int.indicator hm).indicator measurableSet_Iio)]
  apply integral_congr_ae
  filter_upwards [he,volume.ae_ne (lowerCut g)] with z hz hn
  rcases lt_or_gt_of_ne hn with hl|hu
  · simp [S,indicator,hl,hl.not_gt,bits,event,hz.2 hl]
  simp [S,indicator,hu,hu.not_gt,bits,event,hz.1 hu]

theorem Block.inc_charge (b : Block g h r d) (a : Endpoint f g e X s m)
    (hd : σ (firstLow f) ≤ d) (hw : Bounded w) :
    ∀ᵐ p : Pair, p.1 ∈ Ioo (lowerCut g) r → p.2 ∈ Ioo d r →
      inc h w p = upper g w+tail g w p.1 := by
  have he := PairStep.inward_mp.quasiMeasurePreserving.ae
    (b.left.and (b.idle.and (exterior a.firstLow_term hd)))
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he] with p hp hx hi
  refine price a.flat.alt hw p.1 (fun z => (z,p)) ?_
  filter_upwards [hp] with z hz
  refine ⟨fun h' => hz.1 h' hx hi,fun h' => ?_⟩
  have hh : h (z,p) = g (z,p) := hz.2.1 (.inl h')
  rw [hh]
  exact hz.2.2 h' hi.1

theorem Block.in_full (b : Block g h r d) (a : Endpoint f g e X s m)
    (hd : σ (firstLow f) ≤ d) :
    ∀ᵐ v : T, v.2.1 ∈ Ioo d r → v.2.2 ∈ Ioo d r → (h v = true ↔ lowerCut g < v.1) := by
  filter_upwards [b.left,b.idle,measurePreserving_fst.quasiMeasurePreserving.ae
    (volume.ae_ne (lowerCut g)),(measurePreserving_snd.comp measurePreserving_snd :
      MeasurePreserving (fun v:T => v.2.2) volume volume).quasiMeasurePreserving.ae
        (volume.ae_ne (1:I))] with v hv hi hn hn' hx hy
  refine ⟨fun hb => lt_of_le_of_ne (le_of_not_gt fun h' => ?_) hn.symm,
    fun h' => hv h' ⟨(gap a hd).trans hx.1,hx.2⟩ hy⟩
  rw [hi (.inl h')] at hb
  have hu := (threshold_of_bit a.flat.alt hb).trans
    (threshold_le_upperTrace _ _ (lt_of_le_of_ne v.2.2.2.2 hn'))
  have hc : upperTrace g v.1 ≤ σ (lowerCut (flipOuter g)) := a.flat.cap _ h'
  exact hx.1.not_ge ((hu.trans hc).trans
    ((unitInterval.symm_le_symm.mpr a.firstLow_term.leR).trans hd))

theorem Block.out_charge (b : Block g h r d) (a : Endpoint f g e X s m)
    (hd : σ (firstLow f) ≤ d) (t₀ : Division Y Z r d) (hw : Bounded w) :
    ∀ᵐ p : Pair, p.1 ∈ Z → p.2 ∈ Ioo (lowerCut (flipOuter g)) d →
      out (cut g h r Y Z) w p = upper (flipOuter g) w+tail (flipOuter g) w p.2 := by
  have he := PairStep.outward_mp.quasiMeasurePreserving.ae
    (b.right.and (b.idle.and (reverse_outer.quasiMeasurePreserving.ae
      (exterior a.firstLow_term.flip hd))))
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he] with p hp hj hx
  refine price a.flat.flip.alt hw p.2 (fun z => (p.1,p.2,z)) ?_
  filter_upwards [hp] with z hz
  have hn : p.1 ∉ Y := fun he => disjoint_left.mp t₀.sep he hj
  have hn' : p.2 ∉ Y := fun he => hx.2.not_gt (t₀.left he).1
  simp only [cut,ResetData.rule,PairStep.patch,mem_prod,hn,hn',false_and,ite_false]
  refine ⟨fun h' => hz.1 (t₀.right hj) hx h',fun h' => ?_⟩
  have hh : h (p.1,p.2,z) = g (p.1,p.2,z) := hz.2.1 (.inr h')
  rw [hh]
  exact hz.2.2 h' (t₀.right hj).1

lemma Division.out_full (b : Division Y Z r d) (hw : Bounded w) {i j : I}
    (hi : i ∈ Y) (hj : j ∈ Z) : out (cut g h r Y Z) w (i,j) = upper (flipOuter g) w := by
  have hn : j ∉ Y := fun he => disjoint_left.mp b.sep he hj
  rw [out,upper,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with z
  simp only [bits,event,indicator,mem_setOf_eq,cut,ResetData.rule,PairStep.patch,mem_prod,
    hi,hj,hn,false_and,true_and,ite_true,ite_false,decide_eq_true_eq,mem_Ioi,Pi.one_apply]
  split <;> simp

#print axioms Block.out_charge
#print axioms Block.inc_charge
end Colouring.Continuum.Strip.Split
