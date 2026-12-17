module

public import TreeLargeSides

@[expose] public section


/-! A13. A local optimizer on the interval above the flat class at the
complementary price. The two exterior contributions are exact. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip Colouring.Tree
open Collapse (Bounded bbits)

variable {f g h k : Rule} {e X s m l r : I} {p : Blocks}


private lemma within_bits {v : T} (g : Rule) (r : I) (k : Rule)
    (hx : v.1 ∈ region g r) (hy : v.2.1 ∈ region g r) (hz : v.2.2 ∈ region g r) :
    bits (decoder (piece g k r)) v = 1 - bits k v := by
  have he : v ∈ piece g k r ↔ k v ≠ true :=
    ⟨fun h => h.1,fun h => ⟨h,hx,hy,hz⟩⟩
  rw [bits,event_decoder,bits]
  by_cases hk : k v = true <;> simp [indicator,he,event,hk]

private lemma same_bits {v : T} (g : Rule) (r : I) (he : k v = h v) :
    bits (decoder (piece g k r)) v = bits (decoder (piece g h r)) v ∧ bits k v = bits h v := by
  simp only [bits,event_decoder]
  cases he' : h v <;> simp [piece,event,indicator,he,he']

variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Prefix f g h l p) (hr : (r:ℝ)=1-(l:ℝ)+bCut f)
  (hr' : ∀ᵐ i, σ l < i → i < r → p.lo i = σ l ∧ p.hi i = r)

include a b c hr hr'

lemma incoming_sum :
    ∀ᵐ x : Pair, x.1 ∈ Ioo (lowerCut g) r → x.2 ∈ region g r →
    Split.inc (decoder (piece g h r)) 1 x = 1-t g-Split.inc h 1 x := by
  have he := PairStep.inward_mp.quasiMeasurePreserving.ae (incoming_side a b c hr hr')
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx hx₁ hx₂
  have h₁ : x.1 ∈ region g r := ⟨(Layer.order a).trans hx₁.1,hx₁.2⟩
  have h₂ : x ∈ region g r ×ˢ region g r := ⟨h₁,hx₂⟩
  refine piece_sum g r c.meas (F:=fun z => (z,x))
    (measurable_id.prodMk measurable_const) (h₁.1.trans h₁.2)
    (fun z => ⟨fun he => he.1,fun he => ⟨he,h₂⟩⟩) ?_
  filter_upwards [hx] with z hz
  exact hz hx₁ hx₂

lemma outgoing_sum (hk : Measurable k) (hc : changesWithin g h k r) :
    ∀ᵐ x : Pair, x.1 ∈ region g r → x.2 ∈ region g r → (x.1 < lowerCut g → x.2 < lowerCut g) →
    Split.out (decoder (piece g k r)) 1 x = 1-t g-Split.out k 1 x := by
  have he := PairStep.outward_mp.quasiMeasurePreserving.ae (outgoing_side a b c hr hr' hc)
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx hx₁ hx₂ hq
  refine piece_sum g r hk (F:=fun z => (x.1,x.2,z))
    (measurable_const.prodMk (measurable_const.prodMk measurable_id)) (hx₁.1.trans hx₁.2)
    (fun z => ⟨fun he => he.2.2,fun he => ⟨hx₁,hx₂,he⟩⟩) ?_
  filter_upwards [hx] with z hz
  exact hz hx₁ hx₂ hq

theorem top_comparison (hk : Measurable k) (hc : ∀ᵐ v : T, k v ≠ h v →
    v.1 ∈ Ioo (lowerCut g) r ∧ v.2.1 ∈ Ioo (lowerCut (flipOuter g)) r ∧
    v.2.2 ∈ Ioo (lowerCut (flipOuter g)) r ∧ (v.2.1 < lowerCut g → v.2.2 < lowerCut g)) :
    score g k r ≤ score g h r := by
  suffices he : score g k r - score g h r = Split.value k 1 - Split.value h 1 by
    exact sub_nonpos.mp (he.trans_le (sub_nonpos.mpr (Split.val_max c.meas c.opt hk)))
  have hp := price_change (decoder_meas (piece_meas c.meas g r))
    (decoder_meas (piece_meas hk g r)) (1-2*t g)
  rw [event_decoder,event_decoder] at hp
  have hv := price_change c.meas hk 1
  simp only [one_mul] at hv
  rw [score,score,hp,Split.plain hk,Split.plain c.meas,hv]
  apply integral_congr_ae
  have hm : MeasurePreserving (fun v:T => (v.1,v.2.1)) volume volume :=
    measurePreserving_fst.comp volume_preserving_prodAssoc.symm
  filter_upwards [hc,hm.quasiMeasurePreserving.ae (incoming_sum a b c hr hr'),
    measurePreserving_snd.quasiMeasurePreserving.ae (outgoing_sum a b c hr hr' hk hc)]
    with v hd hi ho
  by_cases hh : k v = h v
  · obtain ⟨he₁,he₂⟩ := same_bits g r hh
    simp only [he₁,he₂,sub_self,zero_mul]
  obtain ⟨hx,hy,hz,hxy⟩ := hd hh
  have hx' : v.1 ∈ region g r := ⟨(Layer.order a).trans hx.1,hx.2⟩
  rw [within_bits g r k hx' hy hz,within_bits g r h hx' hy hz,hi hx hy,ho hy hz hxy]
  ring

#print axioms top_comparison
end Colouring.Continuum.Large
