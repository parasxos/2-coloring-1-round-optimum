module

public import SharpSupportTop

@[expose] public section


/-! W04. The first fixed strip removes the height from both averaging lengths. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Mark
open ZPlateau Strip Large Arms
open Collapse (Bounded)
open Hessian (W W_false W_true N D)
variable {f g h : Rule} {e X s m l i j x y : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

include a c

lemma fixed_average (hf:Fixed g l) :
    (β g l-height g l)*(∫ x in Arms.H g l (height g l+Large.gap g),R g l x) ≤
      Large.gap g*(∫ x in arm g l,R g l x) := by
  let w := height g l+Large.gap g
  let A := Arms.H g l w
  let B := arm g l
  let C := Arms.H g l (height g l)
  have hz := gap_p a
  have hw := add_pos c.pos hz
  have hs : A⊆B := H_sub c.right.le
  have hc : C⊆A := H_sub (le_add_of_nonneg_right hz.le)
  have hm := H_mass hw.le (c.right.le.trans (β_cap g l))
  have hr := (R_anti a.flat.meas a.flat.alt l).antitoneOn (J g l)
  have hb := R_bd a.flat.meas l
  have hl : (∫ _ in B \ A,(∫ y in A,R g l y)) ≤ ∫ x in B \ A,Large.gap g*R g l x := by
    refine setIntegral_mono_on (integrable_const _) (hb.int.const_mul _).integrableOn
      ((H_meas ..).diff (H_meas ..)) ?_
    intro x hx
    have hu : (∫ y in A \ C,R g l y) ≤ ∫ _ in A \ C,R g l x :=
      setIntegral_mono_on hb.int.integrableOn (integrable_const _)
        ((H_meas ..).diff (H_meas ..)) fun y hy => H_anti hr hx hy.1
    rw [setIntegral_const,smul_eq_mul,measureReal_sdiff hc (H_meas ..),
      setIntegral_sdiff (H_meas ..) hb.int.integrableOn hc,
      H_mass c.pos.le ((le_add_of_nonneg_right hz.le).trans (c.right.le.trans (β_cap g l))),
      hm,R_top a c hf,sub_zero,add_sub_cancel_left] at hu
    exact hu
  rw [setIntegral_const,smul_eq_mul,measureReal_sdiff hs (H_meas ..),
    integral_const_mul,setIntegral_sdiff (H_meas ..) hb.int.integrableOn hs,
    H_mass (β_pos a c).le (β_cap g l),hm] at hl
  dsimp only [A,B,w] at hl
  linarith only [hl]

include b
lemma integrated_budget :
    (∫ x in arm g l,R g l x) ≤ W₀ g l 0.16/i₀ g l := by
  have h₀ := A_budget a b c (small_payment a b c) (first_width a b c)
  have hd : (∫ x in arm g l,R g l x) ≤ A₀ g l :=
    setIntegral_mono_on (R_bd a.flat.meas l).int.integrableOn
      ((Bounded.const _).sub (P_bd a.flat.meas l)).int.integrableOn (H_meas ..)
      (fun _ hx => (R_box a c hx.1).2)
  exact hd.trans ((le_div_iff₀ (i_pos c)).mpr (by rwa [mul_comm]))

lemma column_short (hf:Fixed g l) (hd:2*(height g l+Large.gap g)<β g l) :
    ∀ᵐ v : Pair,v.1∈J g l \ arm g l → v.2∈Strip.band g →
      column g h l v ≤ (height g l+Large.gap g)*β g l +
        (∫ x in Arms.H g l (height g l+Large.gap g),R g l x) - height g l*w g l v.1 := by
  filter_upwards [no_band a b c,top_bound a b c,positive_B a b c] with v hv ht hp hx hy
  have ho := outX_bounds g c.blocks.meas a.term.sel v
  rcases ho.1.eq_or_lt with he|he
  · exact hv hx.1 he.symm
  have hh := ht hx.1
  rw [R_top a c hf] at hh
  have hc := hp hx.1 hy he
  have hn : 0 ≤ incoming g h l v := integral_nonneg (fun _ => (bits_bounds _ _).1)
  have hz := gap_p a
  have hq : 0 ≤ ∫ x in Arms.H g l (height g l+Large.gap g),R g l x :=
    integral_nonneg (fun _ => R_nn ..)
  linarith only [hh,hq,mul_le_mul_of_nonneg_left ho.2 (sub_nonneg.mpr hc),
    mul_nonneg hz.le hn,mul_lt_mul_of_pos_left hd hz]

#print axioms fixed_average
#print axioms integrated_budget
#print axioms column_short
end Colouring.Continuum.Residual.Mark
