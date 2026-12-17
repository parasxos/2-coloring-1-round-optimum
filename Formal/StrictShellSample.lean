module

public import StrictShellDCT

@[expose] public section


/-! A07. Take all three marker traces along a single regular sequence of ranks. -/
open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}


namespace ShellLimit
variable {δ : ℝ} {M : ℕ → Marker}

def Match (h g : Rule) (l i : I) := ∀ᵐ v:Pair, v.1<σ l → v.2<σ l →
    bits h (i,v)=bits g (i,v) ∧ bits h (v.1,i,v.2)=bits g (v.1,i,v.2) ∧
    bits h (v.1,v.2,i)=bits g (v.1,v.2,i)

lemma match_ae (b : Prefix f g h l p) : ∀ᵐ i, i<σ l → Match h g l i := by
  have mp : MeasurePreserving (fun x:T => (x.2.1,x.2.2,x.1)) volume volume :=
    volume_preserving_prodAssoc.comp Measure.measurePreserving_swap
  have hr := b.residual.and ((centerFirst.quasiMeasurePreserving.ae b.residual).and
    (mp.quasiMeasurePreserving.ae b.residual))
  rw [Measure.volume_eq_prod] at hr
  have aux (v:T) (hv : h v = g v) : bits h v=bits g v := by
    cases h₀ : g v <;> simp [bits,event,Set.indicator,hv,h₀]
  filter_upwards [Measure.ae_ae_of_ae_prod hr] with i hi hi'
  filter_upwards [hi] with v hv h₁ h₂
  exact ⟨aux _ (hv.1 hi' h₁ h₂),aux _ (hv.2.1 h₁ hi' h₂),aux _ (hv.2.2 h₁ h₂ hi')⟩

structure SequenceData (f g : Rule) (l : I) (δ : ℝ) (M : ℕ → Marker) : Prop where
  positive : ∀ n, δ ≤ (M n).bill f g l
  left : ∀ᵐ v:Pair, v.1<σ l → v.2<σ l →
    Tendsto (fun n => (M n).I₀ v) atTop (𝓝 (incomingTrace g l v))
  center : ∀ᵐ v:Pair, v.1<σ l → v.2<σ l →
    Tendsto (fun n => (M n).O v) atTop (𝓝 (centralTrace g l v))
  right : ∀ᵐ v:Pair, v.1<σ l → v.2<σ l →
    Tendsto (fun n => (M n).K₀ v) atTop (𝓝 (outgoingTrace g l v))

lemma sequence (a : Endpoint f g e X s m) (b : Prefix f g h l p)
    (hl : (l:ℝ) < spikeTarget f)
    (hs : ∀ᵐ i, σ (firstLow f) < i → i<σ l → δ ≤ (mark h b.meas i).bill f g l) :
    ∃ M:ℕ → Marker, SequenceData f g l δ M := by
  have hi : l < firstLow f := (lt_min_iff.mp hl).1
  obtain ⟨v,hv,ht,hv'⟩ := sample (unitInterval.symm_lt_symm.mpr hi) (hs.and (match_ae b))
  have hv₀ := fun n => (hv n).2
  have he := ae_all_iff.mpr (fun n => (hv' n).2 (hv₀ n))
  refine ⟨fun n => mark h b.meas (v n),fun n => (hv' n).1 (hv n).1 (hv₀ n),?_,?_,?_⟩
  · filter_upwards [he] with x hx h₁ h₂
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [prior_limit a.flat.alt hv₀ ht x.1 x.2] with n hn
    change 1-bits h (v n,x.1,x.2) = _
    rw [(hx n h₁ h₂).1,hn,sub_sub_cancel]
  · filter_upwards [he] with x hx h₁ h₂
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [middle_limit a.flat.alt hv₀ ht x.1 x.2] with n hn
    change 1-bits h (x.1,v n,x.2) = _
    rw [(hx n h₁ h₂).2.1,hn,sub_sub_cancel]
  · filter_upwards [he] with x hx h₁ h₂
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [incident_limit a.flat.alt hv₀ ht x.1 x.2] with n hn
    change 1-bits h (x.1,x.2,v n) = _
    rw [(hx n h₁ h₂).2.2,hn,sub_sub_cancel]

lemma bit_bound {F : Stripe.Table} (b : Stripe.Bit F) (x : Pair) : |1-F x| ≤ 1 := by
  rcases b.bit x with h|h <;> simp [h]

namespace SequenceData
variable (c : SequenceData f g l δ M)
include c

lemma inc {S : Set I} (hS : ∀ x∈S, x<σ l) :
    Conv (S ×ˢ S) (fun n => (M n).I₀) (incomingTrace g l) :=
  ⟨fun n => (M n).Ib,⟨1,fun n => bit_bound (M n).bl⟩,
    c.left.mono fun _ hx h => hx (hS _ h.1) (hS _ h.2)⟩

lemma cen : Conv (J g l ×ˢ J g l) (fun n => (M n).O) (centralTrace g l) :=
  ⟨fun n => (M n).Ob,⟨1,fun n => bit_bound (M n).bc⟩,
    c.center.mono fun _ hx h => hx h.1.2 h.2.2⟩

lemma out : Conv (J g l ×ˢ J g l) (fun n => (M n).K₀) (outgoingTrace g l) :=
  ⟨fun n => (M n).Kb,⟨1,fun n => bit_bound (M n).br⟩,
    c.right.mono fun _ hx h => hx h.1.2 h.2.2⟩

end SequenceData
#print axioms sequence
end ShellLimit

end Colouring.Continuum.Strip
