module

public import StrictSupportDebit
public import TreeChildFree

@[expose] public section


/-! W02. The shared payment bounds the two nonrectangular corrections simultaneously. -/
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

lemma total_charge {A B W i j U K:ℝ} (hi:0 < i) (hj:0 < j) (hu:0 < U)
    (hk:U≤K) (ha:0≤A) (hb:0≤B) (h₁:i*A≤W) (h₂:j*B≤W) (hs:W < i*j*U)
    (hc:K*(i*A+j*B)-A*B≤K*W) :
    A/j+B/i ≤ 2*(W/(i*j))/(2-W/(i*j)/U) := by
  have hp := mul_pos hi hj
  have h₃ : U*(i*A+j*B)-A*B≤U*W := by
    rcases le_total W (i*A+j*B) with h|h
    · linarith only [hc,mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr h)]
    linarith only [mul_le_mul_of_nonneg_left h hu.le,mul_nonneg ha hb]
  have hw : W/(i*j)/U<1 := (div_lt_one hu).mpr ((div_lt_iff₀ hp).mpr (by rwa [mul_comm]))
  apply (le_div_iff₀ (show 0 < 2-W/(i*j)/U by linarith only [hw])).mpr
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h₃ (show 0≤2*(i*j) by positivity),
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg hj.le hb),
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg hi.le ha)]

include a b c
theorem separate_of (d:Border g l)
    (hs:0.16*(Large.gap g)^2 ≤ bCut f*(Large.gap g-bCut f))
    (hm:let G:=W₀ g l 0.16/(i₀ g l*j₀ g l)
        2*G/(2-G/supportU g l) < u g-α g l-β g l-Large.gap g^2/i₀ g l)
    {R:ℝ} (hf:Forward g h l R) (hb:Backward g h l R) : Separation g h l R := by
  have he := (total_charge (i_pos c) (j_pos c) (U_pos a c) (U_lt a c).le
    (A_nn a b c) (B_nn a b c) (A_budget a b c hs d.alpha.le)
    (B_budget a b c hs d.alpha.le) (short a c) (balance a b c hs d.alpha.le)).trans_lt hm
  have mp : MeasurePreserving (fun v:T => (v.2.1,v.1)) volume volume :=
    Measure.measurePreserving_swap.comp (measurePreserving_fst.comp PairStep.outward_mp.symm)
  filter_upwards [mp.quasiMeasurePreserving.ae (in_charge a b c d hb),
    measurePreserving_snd.quasiMeasurePreserving.ae (out_charge a b c d hf),
    weak_bit c.blocks.meas c.blocks.opt] with v hv ho hw hx hr hy h
  have hu : u g-Large.gap g=1-2*q g := by unfold u Large.gap;ring
  linarith only [he,hu,hv hr hx,ho hr hy,hw.1 h]

#print axioms separate_of


end Colouring.Continuum.Residual.Arms
