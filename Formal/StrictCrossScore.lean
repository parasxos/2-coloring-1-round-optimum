module

public import StrictCrossWing
public import TreeLargeComparison

@[expose] public section


/-! R07. Complemented residual changes equal full changes even after earlier resets. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.CrossStrip
open ZPlateau Hessian Strip Large OneFlat ResetData
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (c : Prefix f g h l p)

open Colouring.Tree
variable {k:Rule}
private lemma within_bits {v : T} (g : Rule) (r : I) (k : Rule)
    (hx : v.1 ∈ Large.region g r) (hy : v.2.1 ∈ Large.region g r) (hz : v.2.2 ∈ Large.region g r) :
    bits (decoder (piece g k r)) v = 1 - bits k v := by
  have he : v ∈ piece g k r ↔ k v ≠ true :=
    ⟨fun h => h.1,fun h => ⟨h,hx,hy,hz⟩⟩
  rw [bits,event_decoder,bits]
  by_cases hk : k v = true <;> simp [indicator,he,event,hk]

private lemma same_bits {v : T} (g : Rule) (r : I) (he : k v = h v) :
    bits (decoder (piece g k r)) v = bits (decoder (piece g h r)) v ∧ bits k v = bits h v := by
  simp only [bits,event_decoder]
  cases he' : h v <;> simp [piece,event,indicator,he,he']


abbrev changed (g h k:Rule) (l:I) := ∀ᵐ v : T, k v ≠ h v →
  v.1 ∈ Ioo (lowerCut g) (σ l) ∧ v.2.1 ∈ Ioo (lowerCut g) (σ l) ∧ v.2.2 ∈ Large.region g (σ l)

variable (ha : area f=0)
include a c ha
lemma inc_sum :
    ∀ᵐ x : Pair, x.1 ∈ Ioo (lowerCut g) (σ l) → x.2 ∈ Ioo (lowerCut g) (σ l) →
    Split.inc (decoder (piece g h (σ l))) 1 x = 1-t g-Split.inc h 1 x := by
  filter_upwards [ae_before (c.upper_pin a),ae_before (low_stop a c ha)] with x hx hd hx₁ hx₂
  have h₁ : x.1 ∈ Large.region g (σ l) := ⟨(Layer.order a).trans hx₁.1,hx₁.2⟩
  have h₂ : x ∈ Large.region g (σ l) ×ˢ Large.region g (σ l) := ⟨h₁,(Layer.order a).trans hx₂.1,hx₂.2⟩
  refine piece_sum g (σ l) c.meas (F:=fun z => (z,x))
    (measurable_id.prodMk measurable_const) (h₁.1.trans h₁.2)
    (fun z => ⟨fun he => he.1,fun he => ⟨he,h₂⟩⟩) ?_
  filter_upwards [hx,hd] with z hz hh
  exact ⟨fun h => hh (h.trans (Layer.order a)) hx₁.1,fun h => hz h hx₁.1 hx₁.2 hx₂.1⟩

include b
lemma out_sum (hk : Measurable k) (hc : changed g h k l) :
    ∀ᵐ x : Pair, x.1 ∈ Ioo (lowerCut g) (σ l) → x.2 ∈ Large.region g (σ l) →
    Split.out (decoder (piece g k (σ l))) 1 x = 1-t g-Split.out k 1 x := by
  filter_upwards [ae_after hc,ae_after (c.earlier a),ae_after (OneFlat.low_vanish a b),
    ae_after c.idle,ae_after (low_full a ha),
    measurePreserving_snd.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g))]
    with x hd hu hl hi hf hn hx₁ hx₂
  have h₁ : x.1 ∈ Large.region g (σ l) := ⟨(Layer.order a).trans hx₁.1,hx₁.2⟩
  refine piece_sum g (σ l) hk (F:=fun z => (x.1,x.2,z))
    (measurable_const.prodMk (measurable_const.prodMk measurable_id)) (h₁.1.trans h₁.2)
    (fun z => ⟨fun he => he.2.2,fun he => ⟨h₁,hx₂,he⟩⟩) ?_
  filter_upwards [hd,hu,hl,hi,hf] with z hd hu hl hi hf
  constructor
  · intro he
    rw [show k (x.1,x.2,z)=h (x.1,x.2,z) from by
          by_contra ht;exact he.not_gt (hd ht).2.2.1,hi (.inr he)]
    exact hl hx₂.1 he
  intro he
  rw [show k (x.1,x.2,z)=h (x.1,x.2,z) from by
        by_contra ht;exact he.not_gt (hd ht).2.2.2]
  rcases lt_or_gt_of_ne hn with h|h
  · rw [hi (.inl (fun hb => h.not_gt hb.2.1))]
    exact hf h ((hx₁.1.trans hx₁.2).trans he)
  exact hu hx₁.1 h (hx₂.2.trans he) he

theorem score_eq (hk : Measurable k) (hc : changed g h k l) :
    score g k (σ l) - score g h (σ l) = Split.value k 1 - Split.value h 1 := by
  have hp := price_change (decoder_meas (piece_meas c.meas g (σ l)))
    (decoder_meas (piece_meas hk g (σ l))) (1-2*t g)
  rw [event_decoder,event_decoder] at hp
  have hv := price_change c.meas hk 1
  simp only [one_mul] at hv
  rw [score,score,hp,Split.plain hk,Split.plain c.meas,hv]
  apply integral_congr_ae
  have hm : MeasurePreserving (fun v:T => (v.1,v.2.1)) volume volume :=
    measurePreserving_fst.comp volume_preserving_prodAssoc.symm
  filter_upwards [hc,hm.quasiMeasurePreserving.ae (inc_sum a c ha),
    measurePreserving_snd.quasiMeasurePreserving.ae (out_sum a b c ha hk hc)]
    with v hd hi ho
  by_cases hh : k v = h v
  · obtain ⟨he₁,he₂⟩ := same_bits g (σ l) hh
    simp only [he₁,he₂,sub_self,zero_mul]
  obtain ⟨hx,hy,hz⟩ := hd hh
  have hx' : v.1 ∈ Large.region g (σ l) := ⟨(Layer.order a).trans hx.1,hx.2⟩
  have hy' : v.2.1 ∈ Large.region g (σ l) := ⟨(Layer.order a).trans hy.1,hy.2⟩
  rw [within_bits g (σ l) k hx' hy' hz,within_bits g (σ l) h hx' hy' hz,hi hx hy,ho hy hz]
  ring

#print axioms score_eq

end Colouring.Continuum.CrossStrip
