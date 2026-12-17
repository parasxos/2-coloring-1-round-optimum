module

public import TreeDialDiff

@[expose] public section

open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Strip.Split
open ZPlateau Colouring.Tree
open Collapse (Bounded bbits)
variable {h k:Rule} {w:I→ℝ}


def Safe (h k:Rule) (w:I→ℝ) (v:T) : Prop :=
  (h v≠true → k v=true → w v.1=0 ∧ w v.2.1=0 ∧ w v.2.2=0 ∧
    0 ≤ inc h w (v.1,v.2.1)+out k w v.2) ∧
  (h v=true → k v≠true → w v.1=0 ∧ w v.2.1=0 ∧ w v.2.2=1 ∧
    inc h w (v.1,v.2.1)+out k w v.2=0 ∧ 0 < priceDiff h k 1 v)

lemma safe_sign (hh:Measurable h) (hk:Measurable k) (hw:Bounded w) (hz:(∫ z,w z)=0)
    {v:T} (ha : Safe h k w v) : 0 ≤ contrast h k w v ∧
    (contrast h k w v=0 → h v=true → k v=true) := by
  by_cases hv:h v=k v
  · cases he:k v <;>simp [he,contrast,chargeDiff,balanceDiff,bits,event,indicator,hv]
  cases h₀:h v
  · have h₁ : k v=true := by cases hz':k v;exact (hv (h₀.trans hz'.symm)).elim;rfl
    obtain ⟨hl,hm,hr,hz'⟩ := ha.1 (by simp [h₀]) h₁
    have hc : contrast h k w v=12*(inc h w (v.1,v.2.1)+out k w v.2) := by
      simp only [contrast,chargeDiff,balanceDiff,price_weight hh hk hw hz,mass₃,weight,
        hl,hm,hr]
      simp [bits,event,indicator,h₀,h₁]
      ring
    exact ⟨hc.symm ▸ mul_nonneg (by norm_num) hz',fun _ _=>h₁⟩
  have h₁ : k v≠true := fun e => hv (h₀.trans e.symm)
  obtain ⟨hl,hm,hr,hz',hp⟩ := ha.2 h₀ h₁
  have hc : contrast h k w v=12*priceDiff h k 1 v := by
    simp only [contrast,chargeDiff,balanceDiff,price_weight hh hk hw hz,mass₃,weight,
      hl,hm,hr,hz']
    simp [bits,event,indicator,h₀,h₁]
    ring
  have hh : 0<contrast h k w v := hc.symm ▸ mul_pos (by norm_num) hp
  exact ⟨hh.le,fun h => (hh.ne' h).elim⟩

theorem keep (hh:Measurable h) (hk:Measurable k) (ho:Optimal 0 h) (ho':Optimal 0 k)
    (hw:Bounded w) (hz:(∫ z,w z)=0) (ha : ∀ᵐ v:T,Safe h k w v) :
    ∀ᵐ v:T,h v=true → k v=true := by
  have hm := ha.mono (fun _ hv => safe_sign hh hk hw hz hv)
  obtain ⟨hb,he⟩ := contrast_zero hh hk ho ho' hw
  have hh := (integral_eq_zero_iff_of_nonneg_ae (hm.mono fun _ h => h.1) hb.int).mp he
  filter_upwards [hh,hm] with v hv hg
  exact hg.2 hv

#print axioms keep
end Colouring.Continuum.Strip.Split
