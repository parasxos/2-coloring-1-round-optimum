module

public import SharpChildLengths
public import TreeTransportFinal
public import TreeTransportShell
public import StrictWeightedLimits

@[expose] public section


/-! W10. The transported areas and tail caps in central units. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large WeightedLayer
variable {f g h : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

abbrev dil (g:Rule) (l:I) := Strip.L g l/u g
abbrev pLeft (g:Rule) (l:I) := leftWidth g l+y g l+
  (costB g l+z g*(y g l+z g))/(leftWidth g l-z g)
abbrev pRight (g:Rule) (l:I) := rightWidth g l+y g l+z g+costA g l/rightWidth g l

include a b c
theorem rise_lengths (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    (dil g l)^2*WeightedLayer.total (residual g l)=costA g l ∧
    (dil g l)^2*WeightedLayer.total (flipOuter (residual g l))=costB g l := by
  have ht := transport_at a b c hp hr
  have hu := upos a.term.sel
  obtain ⟨hl,hh⟩ := areas a b c (regime a b c)
  obtain ⟨hq,he⟩ := cuts a b c (regime a b c)
  rw [selected_total ht.meas ht.alt ht.response hp,
    selected_total (flipOuter_meas ht.meas) (flipOuter_alt ht.alt) ht.response.flip hp]
  change Strip.L g l*q (flipOuter (residual g l)) = α g l at he
  rw [U,←hq,show Strip.cols g l=Strip.L g l-Strip.L g l*q (residual g l) by
    rw [hq,β];ring] at hl
  rw [V,←he,show Strip.rows g l=Strip.L g l-Strip.L g l*q (flipOuter (residual g l)) by
    rw [he,α];ring] at hh
  unfold costA costB dil
  rw [div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact ⟨congrArg (· / (u g)^2) (by linarith only [hl]),
    congrArg (· / (u g)^2) (by linarith only [hh])⟩

theorem shifted (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    dil g l*(t (residual g l)-r)=leftWidth g l-z g ∧
    dil g l*(q (residual g l)-r)=rightWidth g l ∧
    dil g l*(1-(r:ℝ))=1-z g := by
  obtain ⟨hq,he⟩ := cuts a b c (regime a b c)
  have hu := upos a.term.sel
  unfold dil leftWidth rightWidth z i₀ j₀
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,mul_sub,mul_sub,mul_sub,
    mul_one,hq,he,hr,cRank,L_eq]
  field_simp
  have heq : (σ l:ℝ)=1-l := rfl
  have heq2 : (edge g:ℝ)=1-t g := rfl
  rw [heq,heq2]
  constructor
  · ring
  constructor <;> ring

theorem width_caps :
    (∀ᵐ x:I,lowerCut (residual g l)<x →
      tailWidth (residual g l) x≤pLeft g l/dil g l) ∧
    (∀ᵐ x:I,lowerCut (flipOuter (residual g l))<x →
      tailWidth (flipOuter (residual g l)) x≤pRight g l/dil g l) := by
  obtain ⟨hq,he⟩ := cuts a b c (regime a b c)
  have hu := upos a.term.sel
  have hd : 0<dil g l := div_pos (sub_pos.mpr (child_gap a c.blocks).1) hu
  have h₁ : pLeft g l=afterCap g l/u g := by
    unfold pLeft
    rw [first_normal]
    unfold afterCap y z costB leftWidth cRank i₀
    rw [←add_div,←sub_div,div_mul_div_comm,←sq,←add_div,
      show α g l-height g l-Large.gap g=α g l-(height g l+Large.gap g) by ring]
    field_simp
  have h₂ : pRight g l=beforeCap g l/u g := by
    unfold pRight
    rw [second_normal]
    unfold beforeCap costA rightWidth
    field_simp
  constructor
  · filter_upwards [width_left a b c hq] with x hx h'
    rw [le_div_iff₀ hd,mul_comm,h₁,dil,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hx h') hu.le
  filter_upwards [width_right a b c he] with x hx h'
  rw [le_div_iff₀ hd,mul_comm,h₂,dil,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hx h') hu.le

#print axioms rise_lengths
#print axioms shifted
#print axioms width_caps
end Colouring.Continuum.Residual.Arms.Swap
