module

public import TreeChildFrontBill

@[expose] public section


/-! W03. The final marked slot on the residual and on the earlier
strip. The two sides of the strip boundary must both be counted. -/
open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large Hessian
open Collapse (Bounded)
variable {g h : Rule} {l w : I} {p : Blocks} {r m : ℝ} {ρ : I → I}
  {F : I → ℝ} (a : Board g h l w p r ρ) (b : Shift g l w r F m)

include a b
lemma back_charge :
    ∀ᵐ v:Pair,(F v.1+F v.2)*(1-N h v.1 v.2)*dB h F v =
      (J g l ×ˢ H g l r).indicator (fun z => F z.2 * outgoingTrace g l z) v *
        (m*q g) + ((J g l ∪ E₁ l w) ×ˢ E₁ l w).indicator
          (fun z => F z.1 + F z.2) v * (m*q g) := by
  filter_upwards [active_back a b,back_pin a b,back_strip a b,ae_after a.inner,ae_after a.shell]
    with v ha hp hc hi hs
  have hn : (F v.1+F v.2)*(1-N h v.1 v.2)*dB h F v =
      (F v.1+F v.2)*q g*dB h F v := by
    by_cases h₁ : dB h F v=0
    · rw [h₁,mul_zero,mul_zero]
    rw [hp h₁,sub_sub_cancel]
  rw [hn]
  by_cases he : v∈(J g l ∪ E₁ l w) ×ˢ E₁ l w
  · rw [hc he,indicator_of_mem he,indicator_of_notMem
      (show v∉J g l ×ˢ H g l r from fun h => h.2.1.2.not_gt he.2.1)]
    ring
  rw [indicator_of_notMem he]
  have h₀ : F v.1*dB h F v=0 := by
    by_cases hn : dB h F v=0
    · exact mul_eq_zero_of_right _ hn
    obtain ⟨hx,hy⟩ := (ha hn).resolve_right he
    suffices F v.1=0 by rw [this,zero_mul]
    by_contra hb
    have hh := (b.supp _ hb).resolve_right fun h => hx.2.not_gt h.1
    apply hn
    apply b.constant (v:=0)
    filter_upwards [hi,hs] with z hi hs hz
    rcases b.supp _ hz with h|h
    · rw [W_true (hi.square hh hy h),sub_self]
    rw [W_true (hs.late hx.1 hy h.1),sub_self]
  rw [mul_right_comm,add_mul,h₀,zero_add]
  by_cases hx : v∈J g l ×ˢ H g l r
  · have h₁ : dB h F v=m*outgoingTrace g l v := by
      apply b.byPart
      filter_upwards [hi,hs] with z hi hs
      exact ⟨fun h => hi.right hx.1 hx.2 h,
        fun h => by rw [W_true (hs.late hx.1.1 hx.2.1 h.1),sub_self]⟩
    rw [indicator_of_mem hx,h₁];ring
  have hz : F v.2=0 ∨ dB h F v=0 := or_iff_not_imp_left.mpr fun h =>
    of_not_not fun e => hx ⟨((ha e).resolve_right he).1,
      (b.supp _ h).resolve_right fun h => ((ha e).resolve_right he).2.2.not_gt h.1⟩
  rw [indicator_of_notMem hx,mul_eq_zero.mpr hz]
  ring

#print axioms back_charge
end Colouring.Continuum.Residual.Arms
