module

public import StrictMatchSides

@[expose] public section


/-! K07. Comparing weighted trials that alter only the three permitted blocks. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y z ξ : I} {p : Blocks}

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

variable (a:Source g r)
include a
lemma before_sum (hh:Measurable h) (hb:Before g h w) :
    ∀ᵐ x : Pair, x.1 ∈ Ioo (lowerCut g) w → x.2 ∈ Large.region g w →
    Split.inc (decoder (piece g h w)) 1 x = 1-t g-Split.inc h 1 x := by
  have he := PairStep.inward_mp.quasiMeasurePreserving.ae hb
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx hx₁ hx₂
  have h₁ : x.1 ∈ Large.region g w := ⟨a.pins.order.trans hx₁.1,hx₁.2⟩
  have h₂ : x ∈ Large.region g w ×ˢ Large.region g w := ⟨h₁,hx₂⟩
  refine piece_sum g w hh (F:=fun z => (z,x))
    (measurable_id.prodMk measurable_const) (h₁.1.trans h₁.2)
    (fun z => ⟨fun he => he.1,fun he => ⟨he,h₂⟩⟩) ?_
  filter_upwards [hx] with z hz
  exact hz hx₁ hx₂

omit a in
lemma after_sum (hk : Measurable k) (hc : After g k w) :
    ∀ᵐ x : Pair, x.1 ∈ Large.region g w → x.2 ∈ Large.region g w → (x.1 < lowerCut g → x.2 < lowerCut g) →
    Split.out (decoder (piece g k w)) 1 x = 1-t g-Split.out k 1 x := by
  have he := PairStep.outward_mp.quasiMeasurePreserving.ae hc
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx hx₁ hx₂ hq
  refine piece_sum g w hk (F:=fun z => (x.1,x.2,z))
    (measurable_const.prodMk (measurable_const.prodMk measurable_id)) (hx₁.1.trans hx₁.2)
    (fun z => ⟨fun he => he.2.2,fun he => ⟨hx₁,hx₂,he⟩⟩) ?_
  filter_upwards [hx] with z hz
  exact hz hx₁ hx₂ hq

lemma shift (hh:Measurable h) (hk:Measurable k) (hb:Before g h w) (ha:After g h w)
    (hc:changesWithin g h k w) (τ:ℝ) :
    (1+τ-2*t g)*Tree.M (piece g k w)-Tree.J (piece g k w) -
      ((1+τ-2*t g)*Tree.M (piece g h w)-Tree.J (piece g h w)) =
    (1-τ)*Tree.M (event k)-Tree.J (event k)-((1-τ)*Tree.M (event h)-Tree.J (event h)) := by
  have hp := price_change (decoder_meas (piece_meas hh g w))
    (decoder_meas (piece_meas hk g w)) (1+τ-2*t g)
  rw [event_decoder,event_decoder] at hp
  rw [hp,price_change hh hk (1-τ)]
  apply integral_congr_ae
  filter_upwards [hc,at_first (before_sum a hh hb),
    measurePreserving_snd.quasiMeasurePreserving.ae (after_sum hk (ha.same hc))]
    with v hd hi ho
  by_cases hh : k v = h v
  · obtain ⟨he₁,he₂⟩ := same_bits g w hh
    simp only [he₁,he₂,sub_self,zero_mul]
  obtain ⟨hx,hy,hz,hxy⟩ := hd hh
  have hx' : v.1 ∈ Large.region g w := ⟨a.pins.order.trans hx.1,hx.2⟩
  rw [within_bits g w k hx' hy hz,within_bits g w h hx' hy hz,hi hx hy,ho hy hz hxy]
  ring

lemma guarded (hh:WeightedLayer.Guard g h) (hc:changesWithin g h k w) :
    WeightedLayer.Guard g k := by
  have mp : MeasurePreserving (Prod.swap:Pair→Pair) volume volume:=Measure.measurePreserving_swap
  filter_upwards [hh,hc,at_first (mp.quasiMeasurePreserving.ae a.pins.state.flip.active),
    measurePreserving_snd.quasiMeasurePreserving.ae a.pins.state.active] with v hv hd hi ho he
  by_cases h':k v=h v
  · exact h'.trans (hv he)
  obtain ⟨hx,hy,hz,hxy⟩:=hd h'
  rcases he with h|h
  · exact ((ho h).2.not_gt (hxy (ho h).1)).elim
  exact (hy.1.not_gt (hi h).1).elim

lemma top_shift (hh:Measurable h) (hk:Measurable k) (hb:Before g h w) (ha:After g h w)
    (hc:changesWithin g h k w) :
    accrued g k r w - accrued g h r w = WeightedLayer.value k r-WeightedLayer.value h r := by
  rw [accrued_eq hk,accrued_eq hh]
  exact shift a hh hk hb ha hc r

lemma top_comparison (c:Fresh g h r l p) (o:WeightedLayer.Stable g r)
    (hw:σ l < w) (hw':∀ᵐ i,σ l < i → i < w → p.lo i=σ l ∧ p.hi i=w)
    (hk:Measurable k) (hc:changesWithin g h k w) :
    accrued g k r w ≤ accrued g h r w ∧
    (accrued g k r w = accrued g h r w → Tree.M (piece g k w)=Tree.M (piece g h w)) := by
  have hb:=before_cut a c hw hw'
  have ha:=after_cut a c hw hw'
  have he:=top_shift a c.meas hk hb ha hc
  have hg:=guarded a c.guard hc
  rw [c.value] at he
  refine ⟨sub_nonpos.mp (he.trans_le (sub_nonpos.mpr (o.best k hk hg))),fun h₀ => ?_⟩
  have hm:=o.tie k hk hg (sub_eq_zero.mp (he.symm.trans (sub_eq_zero.mpr h₀)))
  have ht:=o.tie h c.meas c.guard c.value
  linarith only [hm,ht,shift a c.meas hk hb ha hc 0,shift a c.meas hk hb ha hc 1]

#print axioms top_comparison

end Colouring.Continuum.Residual.Arms.Step
