module

public import SharpStripRetention

@[expose] public section


/-! A07. Full rows covering the central length are impossible. The
first derivative pays for all large omissions. Use the complete
suffix budget, which also handles a null missing set. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip.Shell
open ZPlateau Hessian
open Collapse (Bounded)

variable {f g h : Rule} {e X s m l y z : I} {p : Blocks} {w₀ w₁ : I → ℝ}
  (d : Shell f g l w₀ w₁) (a : Endpoint f g e X s m) (b : Prefix f g h l p)
  (hr : Frame (t g-l) (u g) (q g-t g) (rm f) (vm f))

include d a b hr

private lemma full_row (hy : y ∈ J g l) :
    (∫ z in J g l, kVal g l (w₀+w₁) y z) ≤
      (∫ z in J g l, last g w₀ z)*(M g l y/L g l)+
      (∫ ξ in band g, w₁ ξ)*unpaid g l y := by
  have hh : (∫ z in J g l, kVal g l (w₀+w₁) y z) ≤ ∫ z in J g l,
      last g w₀ z*(M g l y/L g l)+paidExcess g w₀ w₁ z*unpaid g l y := by
    refine setIntegral_mono_on
      ((kVal_bd a.flat.meas d.both l).comp (measurable_const.prodMk measurable_id)).int.integrableOn
      (((last_bd g d.base).mul (Bounded.const _)).add (d.p_bd.mul (Bounded.const _))).int.integrableOn
      measurableSet_Ioo ?_
    intro z hz
    dsimp only [Function.uncurry,kVal,id_eq]
    rw [unpaid_eq hy]
    have hr₀ : 0 ≤ row (lowerCut g) (σ l) (centralTrace g l) y := integral_nonneg
      fun _ => (ind_box _ _).1
    have hb : 0 ≤ last g w₀ z := by
      unfold last
      linarith only [width_id g,hr.kap,(C_box a.term.sel d.base z).1,
        show 0≤exc g z from measureReal_nonneg]
    exact full_price (by rw [L_eq]; exact add_pos hr.up hr.ap)
      ⟨hr₀,row_cap a.flat.meas (child_gap a b).1.le y⟩ (ind_box _ _)
      (last_cap a b hr d.both (d.range_sum.mono fun _ h hξ => (h hξ).2) hz)
      ⟨hb,last_cap a b hr d.base (d.range₀.mono fun _ h hξ => (h hξ).2) hz⟩
      (d.pp z) (by unfold last paidExcess;ring)
  rw [integral_add ((last_bd g d.base).int.mul_const _).integrableOn (d.p_bd.int.mul_const _).integrableOn,
    integral_mul_const,integral_mul_const,d.paid_total a b] at hh
  exact hh

private lemma whole_gain :
    KGain g l (w₀+w₁) ≤ (∫ z in J g l, last g w₀ z)*(dM g l/L g l)+
      (∫ ξ in band g, w₁ ξ)*(L g l-rows g l) := by
  have he : Bounded (fun y => ∫ z in J g l, kVal g l (w₀+w₁) y z) :=
    row_bd (kVal_bd a.flat.meas d.both l) _ _
  have hx : Bounded (fun y => M g l y/L g l) := by
    simp only [div_eq_mul_inv]
    exact (M_bd a.flat.meas l).mul (Bounded.const _)
  have hh : (∫ y in J g l, ∫ z in J g l, kVal g l (w₀+w₁) y z) ≤ ∫ y in J g l,
      (∫ z in J g l, last g w₀ z)*(M g l y/L g l)+
      (∫ ξ in band g, w₁ ξ)*unpaid g l y := by
    exact setIntegral_mono_on he.int.integrableOn
      (((Bounded.const _).mul hx).add ((Bounded.const _).mul (unpaid_bd a.flat.meas l))).int.integrableOn
      measurableSet_Ioo fun _ hy => d.full_row a b hr hy
  rw [integral_add (hx.int.const_mul _).integrableOn
    ((unpaid_bd a.flat.meas l).int.const_mul _).integrableOn,integral_const_mul,integral_const_mul,
    unpaid_mass a.flat.meas (child_gap a b).1.le,integral_div] at hh
  exact hh

omit hr in
private lemma last_total :
    (∫ z in J g l, last g w₀ z) ≤ u g*L g l-(u g*(q g-t g)+area (flipOuter f)-area f)+
      (q g-t g)*vm f := by
  have hl : (∫ ξ in band g, w₀ ξ) ≤ ∫ _ in band g, vm f :=
    setIntegral_mono_on_ae d.base.int.integrableOn (integrable_const _) measurableSet_Ioo
      (d.range.mono fun _ h hξ => (h hξ).2.2.1)
  rw [setIntegral_const,smul_eq_mul,band_mass a.term.sel] at hl
  unfold last
  rw [integral_add ((Bounded.const _).add (exc_bd g)).int.integrableOn
    (C_bd g d.base).int.integrableOn,integral_add (integrable_const _) (exc_bd g).int.integrableOn,
    setIntegral_const,smul_eq_mul,j_mass a b,C_total a b d.base d.range₀,L_eq]
  linarith only [hl,price_total a l,congrArg (·*(u g+(t g-l))) (width_id g)]

theorem short_rows {k : ℝ} (hk : Sharp.BinaryMinimum gamma k) (hd : 0.003 < q f-t f)
    (hl : (l:ℝ)<0.303*t f) : rows g l < u g := by
  by_contra! hp
  have hi := incoming_gain a b
  rw [slope_zero hp,mul_zero,zero_mul] at hi
  have ho := loss_full a b (sub_pos.mp hr.ap) hp
  have hh : L g l*(area (flipOuter f)/(t g-l))+(q g-t g)*vm f <
      u g*(q g-t g)+area (flipOuter f)-area f := by
    have hu : u g=u f := by rw [u,u,a.q_eq,a.t_eq]
    rw [L,unitInterval.coe_symm_eq,hu,a.q_eq,a.t_eq,sub_right_comm (1:ℝ) (l:ℝ)]
    exact suffix_budget a hk hd b.flat hl
  have hc : (∫ z in J g l, last g w₀ z) ≤ (u g-area (flipOuter f)/(t g-l))*L g l := by
    linarith only [d.last_total a b,hh]
  have hL : 0 < L g l := by rw [L_eq]; exact add_pos hr.up hr.ap
  have hn : 0 ≤ dM g l := missing_nonneg a.flat.meas (child_gap a b).1.le
  have hb : (∫ z in J g l, last g w₀ z)*(dM g l/L g l) ≤ (u g-area (flipOuter f)/(t g-l))*dM g l := by
    rw [← mul_div_assoc,div_le_iff₀ hL]
    linarith only [mul_le_mul_of_nonneg_right hc hn]
  have hx : L g l-rows g l ≤ t g-l := by rw [L_eq];linarith only [hp]
  linarith only [hi,ho,d.profit,d.whole_gain a b hr,hb,mul_le_mul_of_nonneg_left hx d.tb]

#print axioms short_rows
end Colouring.Continuum.Strip.Shell
