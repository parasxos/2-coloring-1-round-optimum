module

public import TreeProjectionEdge

@[expose] public section


/-! The terminal class fills the smaller upper cut if t/q ≥ .44. -/

noncomputable section
namespace Colouring.Sharp.BandData

variable {q t u a b A B e X κ : ℝ} (h : BandData q t u a b A B e X κ)
include h

private theorem epsilon_cost :
    (0.88+funds q t u b A B)*(0.5+eps q t b) < 0.88*0.88/1.44 := by
  let z := eps q t b
  have hp : 0 < 0.5+z := by unfold z; linarith only [(abs_lt.mp h.eps_bound).1]
  have hz : z < 0.108 := lt_of_le_of_lt (le_abs_self _) h.eps_bound
  have hi : 0.88+funds q t u b A B < 0.97052-0.824256*z := by
    have hh := h.full
    change funds q t u b A B < 0.046-3.816*z^2 at hh
    linarith only [hh,sq_nonneg (z-0.108),hz,hp]
  change (0.88+funds q t u b A B)*(0.5+z) < _
  norm_num
  linarith only [mul_lt_mul_of_pos_right hi hp,sq_nonneg (z-0.108),hz]

private theorem ratio_cash (ht : 0.44*q ≤ t) :
    funds q t u b A B * (t+b) ≤ 0.88*(t-b) := by
  have hz : (0.5+eps q t b)*(q+t) = t+b := by
    rw [add_mul,eps,div_mul_cancel₀ _ (add_pos h.qp h.tp).ne']
    ring
  have ha := mul_lt_mul_of_pos_right h.epsilon_cost (add_pos h.qp h.tp)
  rw [mul_assoc, hz] at ha
  norm_num at ha
  linarith only [ha,ht]

private theorem tight_cash (ht : 0.44*q ≤ t) :
    0.88*B ≤ funds q t u b A B*(u-(X-q))*(t+b) := by
  let y := 0.88*B/(u*(t+b))
  have he : e ≤ q-t+2.59*q*y := h.edge_loss
  have hy : y ≤ 0.046 := by
    have ha := h.small
    unfold funds at ha
    unfold y
    linarith only [ha,div_nonneg h.Ap (mul_pos h.qp h.up).le]
  have hm : q * funds q t u b A B ≤ q-e := by
    linarith only [he,ht,mul_le_mul_of_nonneg_left hy h.qp.le,
      mul_le_mul_of_nonneg_left h.small.le h.qp.le,h.qp]
  have hc := (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr h.lower)).trans h.xcap
  have hb : u*(t+b)*y = 0.88*B :=
    mul_div_cancel₀ _ (mul_pos h.up (add_pos h.tp h.bpo)).ne'
  apply le_of_mul_le_mul_left _ h.qp
  rw [← hb]
  have hh : q*u*funds q t u b A B = A+q*u*y := h.charge_id
  linarith only [mul_le_mul_of_nonneg_right hc (add_pos h.tp h.bpo).le,
    congrArg (fun x => x*(t+b)) hh]

theorem short (hl : t-B/(u-(X-q)) < b) : t < 0.44*q := by
  by_contra! h'
  have hp : 0 < u-(X-q) := by linarith only [h.Xsmall,h.up]
  have hc := mul_le_mul_of_nonneg_right (h.ratio_cash h') hp.le
  have hh := (lt_div_iff₀ hp).mp (sub_lt_comm.mp hl)
  linarith only [hh,hc,h.tight_cash h']

end Colouring.Sharp.BandData
