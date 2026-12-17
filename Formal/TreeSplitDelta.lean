module

public import TreeSplitSections

@[expose] public section


/-! A09. The exact signed change in the weighted three-variable
integrand factors into two products, one for each changed section. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip.Split
open ZPlateau Colouring.Tree
open Collapse (Bounded bbits)

variable {f g h k : Rule} {e X s m l β r d : I} {w : I → ℝ} {Y Z : Set I}

def cost (g : Rule) (r : I) (w : I → ℝ) (U : ℝ) :=
  (Ioo (lowerCut g) r).indicator (fun z => w z*(U-tail g w z))

lemma cost_bd (ha : Alternating g) (r : I) (hw : Bounded w) (U : ℝ) :
    Bounded (cost g r w U) :=
  (hw.mul ((Bounded.const _).sub (tail_bd ha hw))).indicator measurableSet_Ioo

def tensor (a b c : I → ℝ) (v : T) := a v.1 * (b v.2.1 * c v.2.2)

private lemma bits_eq {v : T} (he : h v = true ↔ k v = true) : bits h v = bits k v := by
  cases hv : k v <;> simp [bits,event,indicator,Bool.eq_iff_iff.mpr he,hv]

private lemma off {v : T} {A B : Set I}
    {a b c : I → ℝ} (h : ¬(v.1 ∈ A ∧ v.2.1 ∈ B)) :
    tensor (A.indicator a) (B.indicator b) c v = 0 := by
  by_cases hx : v.1 ∈ A
  · rw [tensor,indicator_of_notMem (show v.2.1 ∉ B from fun hy => h ⟨hx,hy⟩),
      zero_mul,mul_zero]
  rw [tensor,indicator_of_notMem hx,zero_mul]

private lemma off' {v : T} {A B : Set I}
    {a b c : I → ℝ} (h : ¬(v.2.1 ∈ A ∧ v.2.2 ∈ B)) :
    tensor a (A.indicator b) (B.indicator c) v = 0 := by
  by_cases hx : v.2.1 ∈ A
  · rw [tensor,indicator_of_notMem (show v.2.2 ∉ B from fun hy => h ⟨hx,hy⟩),
      mul_zero,mul_zero]
  rw [tensor,indicator_of_notMem hx,zero_mul,mul_zero]

theorem delta (a : Endpoint f g e X s m) (b : Block g h r d) (t₀ : Division Y Z r d)
    (hd : σ (firstLow f) ≤ d) (hw : Bounded w) :
    ∀ᵐ v : T, mass₃ w v*(bits (cut g h r Y Z) v-bits h v)*
      ((∫ z, w z)-inc h w (v.1,v.2.1)-out (cut g h r Y Z) w v.2) =
    tensor (Y.indicator w) (Z.indicator w) (cost (flipOuter g) d w (base g w)) v -
    tensor (cost g r w (base g w)) (Y.indicator w) (Z.indicator w) v := by
  have mp : MeasurePreserving (fun v:T => (v.1,v.2.1)) volume volume :=
    measurePreserving_fst.comp volume_preserving_prodAssoc.symm
  have mr : MeasurePreserving (fun v:T => v.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  have hq := gap a hd
  have ht := (Layer.order a).trans hq
  filter_upwards [b.in_full a hd,b.full,mp.quasiMeasurePreserving.ae (b.inc_charge a hd hw),
    measurePreserving_snd.quasiMeasurePreserving.ae (b.out_charge a hd t₀ hw),
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne r),
    mr.quasiMeasurePreserving.ae (volume.ae_ne d)]
    with v he he' hn ho hr hz
  by_cases hi : v.2.1 ∈ Y ∧ v.2.2 ∈ Z
  · have hh : ¬(v.1 ∈ Y ∧ v.2.1 ∈ Z) := fun h => disjoint_left.mp t₀.sep hi.1 h.2
    have hu : cut g h r Y Z v = true ↔ r < v.1 := by
      simp only [cut,ResetData.rule,PairStep.patch,mem_prod,hi.1,hi.2,true_and,ite_true,decide_eq_true_eq]
    have hv := he (t₀.left hi.1) (t₀.right hi.2)
    rw [off hh,zero_sub,tensor,indicator_of_mem hi.1,indicator_of_mem hi.2,cost]
    by_cases hx : v.1 ∈ Ioo (lowerCut g) r
    · have h₁ := Hessian.W_zero (hu.not.mpr hx.2.not_gt)
      have h₂ := Hessian.W_one (hv.mpr hx.1)
      change bits _ v = 0 at h₁
      change bits _ v = 1 at h₂
      rw [h₁,h₂,hn hx (t₀.left hi.1),t₀.out_full hw hi.1 hi.2,indicator_of_mem hx]
      unfold base mass₃
      ring
    have heq : r < v.1 ↔ lowerCut g < v.1 :=
      ⟨fun h => hq.trans ((t₀.left hi.1).1.trans ((t₀.left hi.1).2.trans h)),
        fun h => lt_of_le_of_ne (le_of_not_gt fun h' => hx ⟨h,h'⟩) hr.symm⟩
    rw [bits_eq ((hu.trans heq).trans hv.symm),sub_self,mul_zero,zero_mul,indicator_of_notMem hx,
      zero_mul,neg_zero]
  rw [off' hi,sub_zero]
  by_cases hj : v.1 ∈ Y ∧ v.2.1 ∈ Z
  · have hu : cut g h r Y Z v = true ↔ lowerCut (flipOuter g) < v.2.2 := by
      simp only [cut,ResetData.rule,PairStep.patch,ite_eq_right (show v.2 ∉ Y ×ˢ Z from hi),mem_prod,hj.1,hj.2,
        true_and,ite_true,decide_eq_true_eq]
    have hv := he' (t₀.left hj.1) (t₀.right hj.2)
    rw [tensor,indicator_of_mem hj.1,indicator_of_mem hj.2,cost]
    by_cases hx : v.2.2 ∈ Ioo (lowerCut (flipOuter g)) d
    · have h₁ := Hessian.W_one (hu.mpr hx.1)
      have h₂ := Hessian.W_zero (hv.not.mpr hx.2.not_gt)
      change bits _ v = 1 at h₁
      change bits _ v = 0 at h₂
      have hy := t₀.left hj.1
      rw [h₁,h₂,hn ⟨hq.trans hy.1,hy.2⟩ (t₀.right hj.2),high_tail a hd hy.1,ho hj.2 hx,
        indicator_of_mem hx]
      unfold base mass₃
      ring
    have heq : lowerCut (flipOuter g) < v.2.2 ↔ d < v.2.2 :=
      ⟨fun h => lt_of_le_of_ne (le_of_not_gt fun h' => hx ⟨h,h'⟩) hz.symm,ht.trans⟩
    rw [bits_eq ((hu.trans heq).trans hv.symm),sub_self,mul_zero,zero_mul,indicator_of_notMem hx,
      mul_zero,mul_zero]
  have hk : cut g h r Y Z v = h v := by
    simp only [cut,ResetData.rule,PairStep.patch,ite_eq_right (show v.2 ∉ Y ×ˢ Z from hi),
      ite_eq_right (show (v.1,v.2.1) ∉ Y ×ˢ Z from hj)]
  rw [off hj,bits_eq (iff_of_eq (congrArg (· = true) hk)),sub_self,mul_zero,zero_mul]

#print axioms delta
end Colouring.Continuum.Strip.Split
