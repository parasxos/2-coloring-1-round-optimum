module

public import SharpSupportShort
public import SharpSupportFinal

@[expose] public section


/-! W04. Sharper high-column price from the constant phase. -/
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


def shortRate (g:Rule) (l:I) :=
  max (Large.gap g*(u g+height g l-β g l)/(β g l-height g l)-height g l) 0

include a b c
theorem high_sharp (hf:Fixed g l) :
    (∫ v in (Strip.J g l \ arm g l) ×ˢ Strip.band g, column g h l v) ≤
      Large.gap g*((height g l+Large.gap g)*β g l*(u g+height g l-β g l) +
        shortRate g l*(W₀ g l 0.16/i₀ g l)) := by
  let t := height g l+Large.gap g
  let L := u g+height g l-β g l
  let K := ∫ x in arm g l,R g l x
  let A := ∫ x in Arms.H g l t,R g l x
  have hc := gap_p a
  have hv := (Bounded.const (height g l)).mul (w_bd a.flat.meas l)
  have he := column_average a.term.sel (band_of_high _ _) (column_bd g l c.blocks.meas)
    ((Bounded.const _).sub hv) (column_short a b c hf (border_test a b c).1)
  rw [integral_sub (integrable_const _) hv.int.integrableOn,setIntegral_const,smul_eq_mul,
    integral_const_mul,w_integral a.flat.meas,high_size a c] at he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
  have hL : 0 ≤ L := (show 0 ≤ volume.real (J g l \ arm g l) from
    measureReal_nonneg).trans_eq (high_size a c)
  have hK : 0 ≤ K := integral_nonneg (fun _ => R_nn ..)
  have hβ : 0<β g l-height g l := by linarith only [c.right,hc]
  have h₀ : A ≤ Large.gap g*K/(β g l-height g l) :=
    (le_div_iff₀ hβ).mpr (by rw [mul_comm];exact fixed_average a c hf)
  have h₁ : L*A-height g l*K ≤ shortRate g l*K := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hK)
    rw [sub_mul _ (height g l) K]
    exact sub_le_sub (show L*A ≤ Large.gap g*L/(β g l-height g l)*K by
      exact (mul_le_mul_of_nonneg_left h₀ hL).trans_eq (by ring)) le_rfl
  change L*(t*β g l+A)-height g l*K ≤ t*β g l*L+shortRate g l*_
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (integrated_budget a b c)
    (show 0≤ shortRate g l from le_max_right ..))
  linarith only [h₂]

theorem interface_sharp (hm:Bottom g l) (hf:Fixed g l) :
    interface g h l ≤ Large.gap g*((height g l+Large.gap g)*β g l*
      (u g+height g l-β g l+2*Large.gap g)+shortRate g l*(W₀ g l 0.16/i₀ g l)) := by
  have hl := low_sharp a b c hm
  have hh := high_sharp a b c hf
  have hs : (Strip.J g l \ arm g l) ×ˢ Strip.band g =
      (Strip.J g l ×ˢ Strip.band g) \ (arm g l ×ˢ Strip.band g) := by
    ext v
    simp only [mem_prod,Set.mem_sdiff]
    tauto
  rw [hs,setIntegral_sdiff ((Arms.H_meas ..).prod measurableSet_Ioo)
    (column_bd g l c.blocks.meas).int.integrableOn
    (show arm g l ×ˢ Strip.band g ⊆ Strip.J g l ×ˢ Strip.band g from fun _ h => ⟨h.1.1,h.2⟩)] at hh
  rw [channels g l c.blocks.meas]
  linarith only [hl,hh]

theorem last_test (hm:Bottom g l) (hf:Fixed g l) :
    Support.Last (Large.gap g/u g) (height g l/u g) ((α g l-height g l)/u g)
      ((β g l-height g l-Large.gap g)/u g) := by
  have hu := upos a.term.sel
  have hz := gap_p a
  have hw := (sharp_floor a b c).trans (interface_sharp a b c hm hf)
  apply (valid a b c).signs.2
  apply le_of_mul_le_mul_left _ (pow_pos hu 3)
  refine le_trans (le_of_add_le_add_left (le_of_mul_le_mul_left hw hz)) ?_
  have hβ : 0<β g l-height g l := by linarith only [c.right,hz]
  have hr : Support.nextR (Large.gap g/u g) (height g l/u g)
      ((β g l-height g l-Large.gap g)/u g) = shortRate g l/u g := by
    unfold Support.nextR shortRate
    rw [← max_div_div_right hu.le,zero_div,←add_div,sub_add_cancel]
    congr 1
    field_simp
    ring
  rw [hr,Support.A_scale hu]
  exact le_of_eq (by unfold W₀ i₀;field_simp)

#print axioms last_test
end Colouring.Continuum.Residual.Mark
