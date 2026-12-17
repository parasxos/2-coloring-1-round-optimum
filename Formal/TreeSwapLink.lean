module

public import TreeSwapCore

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large Hessian
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l w : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n) (d : Regime g h l)
variable {A B:Tables} {T:Plan}

lemma Y_clear (hq:lowerCut g<σ l) (ht:Valid g l T) :
    ∀ᵐ i:I,i∈J g l → T.Y i≠0 → xR g l T i=Strip.L g l := by
  filter_upwards [ae_rev ht.touches] with i hi hx hh
  have he : xR g l T i=∫ _ in J g l,(1:ℝ) :=
    setIntegral_congr_ae measurableSet_Ioo (hi.mono fun _ hy h => (hy h hx).2.2 hh)
  rw [he,setIntegral_const,smul_eq_mul,mul_one,massIoo hq.le]
  try rfl

def fee (f g:Rule) (l:I) (T:Plan) (i:I) :=
  (T.X i-1)*(bCut f+cRank g l)+Large.gap g*bandBit g l i+T.Y i*cRank g l

include a b c d
set_option maxHeartbeats 600000 in
lemma link_entry (hw:(w:ℝ)=1-(l:ℝ)+bCut f) (hw':σ l<w) (ht:Valid g l T)
    (ha:∀ᵐ v:Pair,Basis g l w A v) (hb:∀ᵐ v:Pair,Change g l w T A B v) :
    ∀ᵐ v:Pair,v∈J g l ×ˢ Strip.band g → link h A B T v = fee f g l T v.1 := by
  have hq := (child_gap a c.blocks).1
  filter_upwards [band_degrees a b c d,
    measurePreserving_fst.quasiMeasurePreserving.ae (c_col ha),
    measurePreserving_fst.quasiMeasurePreserving.ae (b_col hq hw' ha hb),
    measurePreserving_snd.quasiMeasurePreserving.ae (b_row a.term.sel ht ha hb),
    measurePreserving_fst.quasiMeasurePreserving.ae ht.disjoint,
    measurePreserving_fst.quasiMeasurePreserving.ae (Y_clear hq ht)]
    with v hd h₁ h₂ h₃ hs hx hv
  obtain ⟨hl,hr⟩ := hs hv.1
  have he : T.Y v.1*xR g l T v.1=T.Y v.1*Strip.L g l := by
    by_cases h:T.Y v.1=0
    · rw [h,zero_mul,zero_mul]
    rw [hx hv.1 h]
  rw [Strip.L,unitInterval.coe_symm_eq] at he
  rw [link,lCost,cCost,h₁ (.inl hv.1),h₂.1 hv.1,h₃.2 hv.2,(hd hv.2).1 hv.1,
    hw,fee,cRank,Mark.height_gap]
  linear_combination he - Large.gap g*hl - Large.gap g*hr

lemma link_sum (hw:(w:ℝ)=1-(l:ℝ)+bCut f) (hw':σ l<w) (ht:Valid g l T)
    (ha:∀ᵐ v:Pair,Basis g l w A v) (hb:∀ᵐ v:Pair,Change g l w T A B v) :
    (∫ v in J g l ×ˢ Strip.band g,link h A B T v)=
      Large.gap g*(((∫ i in J g l,T.X i)-Strip.L g l)*(bCut f+cRank g l)+
        Large.gap g*β g l+(∫ i in J g l,T.Y i)*cRank g l) := by
  have hℓ : volume.real (J g l)=Strip.L g l := massIoo (child_gap a c.blocks).1.le
  have hβ : (∫ i in J g l,bandBit g l i)=β g l := by
    rw [bandBit,integral_indicator_one (H_meas ..),measureReal_def,
      Measure.restrict_apply (H_meas ..),inter_eq_left.mpr (H_J ..)]
    exact H_mass (β_pos a c).le (β_cap _ _)
  have ih : Bounded (bandBit g l) := Bounded.one.indicator (H_meas ..)
  have ix := (ht.xi.sub (Bounded.const 1)).mul (Bounded.const (bCut f+cRank g l))
  have ib := (Bounded.const (Large.gap g)).mul ih
  have iy := ht.yi.mul (Bounded.const (cRank g l))
  rw [setIntegral_congr_ae (measurableSet_Ioo.prod measurableSet_Ioo) (link_entry a b c d hw hw' ht ha hb),
    fst_int (fee f g l T),band_mass a.term.sel]
  unfold fee
  rw [
    integral_add (ix.add ib).int.integrableOn iy.int.integrableOn,
    integral_add ix.int.integrableOn ib.int.integrableOn,
    integral_mul_const,integral_mul_const,integral_const_mul,
    integral_sub ht.xi.int.integrableOn (integrable_const _),setIntegral_const,
    smul_eq_mul,mul_one,hℓ,hβ]
  try rfl

#print axioms link_sum
end Colouring.Continuum.Residual.Arms.Swap
