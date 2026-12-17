module

public import StrictWideCharge
public import SharpSupportExtension

@[expose] public section


/-! W04. The ordered trial forces complete incoming saturation for every exceptional pair. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)

abbrev Wide (g:Rule) (l:I) :=
  Support.Extension (u g) (Large.gap g) (height g l) (α g l) (β g l)
variable (d:Margins g l) (wide:Wide g l)
include a b c d wide

theorem lift_margin :
    ∀ᵐ x:I,x∈leftSet g l →
      Large.gap g*(α g l*i₀ g l+B₀ g l) <
        i₀ g l*(height g l+Large.gap g)*(nA g l x-height g l) := by
  have hb : B₀ g l ≤ W₀ g l 0.16/j₀ g l :=
    (le_div_iff₀ (j_pos c)).mpr (by rw [mul_comm];exact B_budget a b c (Mark.small_payment a b c) d.2.1.le)
  have hc : B₀ g l*(Large.gap g+i₀ g l*(height g l+Large.gap g)/height g l) <
      height g l*i₀ g l*(i₀ g l-Large.gap g) :=
    (mul_le_mul_of_nonneg_right hb (add_nonneg (d_pos a c).le
      (div_nonneg (mul_pos (i_pos c) (h_pos a c)).le c.pos.le))).trans_lt wide.first
  filter_upwards [obstruction_left a b c] with x hx h'
  have hu : nA g l x≤α g l := sub_nonneg.mp ((mass_col a c h'.1) ▸
    show 0≤∫ y in rightSet g l,centralTrace g l (y,x) from integral_nonneg (fun _ => (ind_box _ _).1))
  have hi : height g l*(α g l-nA g l x)≤B₀ g l := by
    apply le_of_mul_le_mul_left _ (i_pos c)
    have he := hx h'
    unfold i₀ at *
    linarith only [he,mul_le_mul_of_nonneg_right (sub_le_sub_right hu (height g l)) (B_nn a b c),
      show i₀ g l=α g l-height g l from rfl]
  have hw : α g l-nA g l x ≤ B₀ g l/height g l :=
    (le_div_iff₀ c.pos).mpr (by rwa [mul_comm])
  have ht := mul_le_mul_of_nonneg_left hw (mul_pos (i_pos c) (h_pos a c)).le
  unfold i₀ at *
  linarith only [hc,ht,show B₀ g l*((α g l-height g l)*(height g l+Large.gap g)/height g l)=
    (α g l-height g l)*(height g l+Large.gap g)*(B₀ g l/height g l) from by ring]

theorem low_pin : ∀ᵐ v:Pair,v.1∈leftSet g l → v.2∈J g l → N h v.1 v.2<q g →
    N h v.1 v.2≤(l:ℝ) := by
  have hN := (Hessian.N_bd c.blocks.meas).meas
  have hm : MeasurableSet {v:Pair|v.1∈leftSet g l → v.2∈J g l → N h v.1 v.2<q g →
      N h v.1 v.2≤(l:ℝ)} := by
    simp only [imp_iff_not_or]
    exact ((H_meas _ _ _).preimage measurable_fst).compl.union
      ((measurableSet_Ioo.preimage measurable_snd).compl.union
        ((measurableSet_lt hN measurable_const).compl.union (measurableSet_le hN measurable_const)))
  have d' := border_margins a b c d
  rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae hm]
  filter_upwards [ae_fwd (border_costs a b c d'.left d'.right),ae_fwd (lift_trial a b c),ae_fwd (lift_upper a b c d'),lift_margin a b c d wide]
    with x hh ht hu hw
  filter_upwards [ht,hu,exchange_out a b c d' x,hh]
    with y he hc hd hp hx hy hn
  by_contra! h'
  have hz : y∉leftSet g l := fun hz => hn.not_gt ((hp hx.1 hy).1 hz)
  have ha : 0<residualN h l x y := sub_pos.mpr h'
  have hl := (mul_le_mul_of_nonneg_left (he hx.1 hy) (mul_pos (i_pos c) (h_pos a c)).le).trans
    ((hc hx.1 hy hn).trans (mul_le_mul_of_nonneg_left (hd ⟨hy,hz⟩) (mul_pos ha (d_pos a c)).le))
  linarith only [hl,mul_lt_mul_of_pos_left (hw hx) ha]

#print axioms low_pin


end Colouring.Continuum.Residual.Arms
