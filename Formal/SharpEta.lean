module

public import SharpEtaTrial

@[expose] public section


/-! Alt-contact (2). The bound on a positive outgoing section follows
by evaluating the all-incoming comparison twice. The second evaluation
uses the larger omission price available beyond the cut. -/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open Colouring.Tree

private theorem floor_scalar {q d e L Z Y : ℝ} (hd : 0 < d)
    (hq : d < q) (he : d < e) (hz : 0 ≤ Z)
    (hgap : (q-d)*Z + (max (Z-(q-d)) 0)^2/4 ≤ q*L)
    (h : ∀ R : ℝ, 0 ≤ R → (R = 0 ∨ L+R ≤ e-d) →
      (L+R)*e-q*R ≤ (e-d)*Y) : Z ≤ Y := by
  have h₀ : L*e ≤ (e-d)*Y := by simpa using h 0 le_rfl (Or.inl rfl)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr he)
  rcases le_total e q with hq'|hq'
  · apply le_trans _ h₀
    apply le_of_mul_le_mul_left _ (hd.trans hq)
    have h₁ : (q-d)*Z ≤ q*L := by
      linarith only [hgap,sq_nonneg (max (Z-(q-d)) 0)]
    linarith only [mul_le_mul_of_nonneg_right h₁ (hd.trans he).le,
      mul_nonneg (mul_nonneg hd.le hz) (sub_nonneg.mpr hq')]
  · have h₁ : q*L+(e-q)*(e-d) ≤ (e-d)*Y := by
      rcases le_total L (e-d) with hL|hL
      · have h₂ := h (e-d-L) (sub_nonneg.mpr hL) (Or.inr (by linarith))
        linarith only [h₂]
      · linarith only [h₀,mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hq')]
    linarith only [hgap,h₁,sq_nonneg (2*(e-q)-max (Z-(q-d)) 0),
      mul_le_mul_of_nonneg_left (le_max_left (Z-(q-d)) 0) (sub_nonneg.mpr hq')]

variable {f : Rule} {τ σ₀ : ℝ}

theorem Onset.extra_outgoing (o : Onset τ f) (hσ : 0 < σ₀)
    (hgap : let q := (lowerCut f:ℝ)
            let t := (lowerCut (flipOuter f):ℝ)
            let d := 1-τ
            let h := t-d
            let c := q-d
            let B := area (flipOuter f)
            0 ≤ d*h-q*B/d-c*σ₀-(max (σ₀-(q-t)) 0)^2/4) :
    ∀ᵐ p : I × I, lowerCut (flipOuter f) ≤ p.1 → p.1 < lowerCut f →
      lowerCut f < p.2 → p.2 < upperTrace f p.1 →
      (lowerCut (flipOuter f):ℝ)-(1-τ)+σ₀ ≤ Tree.outgoing (event f) p := by
  have hx : MeasurePreserving (Prod.fst : I × I → I) volume volume := measurePreserving_fst
  filter_upwards [incoming_of_ordered o.meas o.two_optimal.1,
      hx.quasiMeasurePreserving.ae o.low_incoming,out_positive_lt o.response] with p hp hl hn
  intro _ hi hw h
  obtain ⟨z,hz⟩ := lt_iSup_iff.mp h
  obtain ⟨hz',hz''⟩ := lt_iSup_iff.mp hz
  have hpos := out_positive_of_bit o.alt hz' (bit_of_lt o.alt hz'')
  have hn' : Tree.incoming (event f) p < τ := hn hpos
  let q := (lowerCut f:ℝ)
  let t := (lowerCut (flipOuter f):ℝ)
  let d := 1-τ
  let B := area (flipOuter f)
  let e := 1-Tree.incoming (event f) p
  let L := t-d-B/d
  let Z := t-d+σ₀
  have hd : 0 < d := sub_pos.mpr o.lt
  have he : d < e := sub_lt_sub_left hn' _
  have hz : 0 ≤ Z := (add_pos (sub_pos.mpr o.cuts.2.2.2.1) hσ).le
  apply floor_scalar (L := L) hd o.cuts.2.2.1 he hz
  · have heq : Z-(q-d) = σ₀-(q-t) := by unfold Z; ring
    rw [heq]
    change 0 ≤ d*(t-d)-q*B/d-(q-d)*σ₀-(max (σ₀-(q-t)) 0)^2/4 at hgap
    unfold Z L
    rw [mul_div_assoc] at hgap
    linarith only [hgap]
  · have heq : e-d = τ-Tree.incoming (event f) p := by unfold e d; ring
    rw [heq]
    exact fun _ hr hr' => incoming_floor o.meas o.alt hi hw hp (hl hi) hr hr'

#print axioms Onset.extra_outgoing
end Colouring.Continuum
