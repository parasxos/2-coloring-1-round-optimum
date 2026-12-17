module

public import StrictFlatActive

@[expose] public section


/-! A14. Integrate cumulative strip widths including the current strip. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.OneFlat
open ZPlateau Hessian Strip ResetData
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (c : Prefix f g h l p)


variable {d : I}
include a c

lemma depth : ∀ᵐ y:I, lowerCut g<y → ∀ᵐ z:I,
    (lowerCut g<z → z<σ l → (l:ℝ)≤D h y z) ∧ (σ l<z → 1-(p.lo z:ℝ) ≤ D h y z) := by
  have hq : lowerCut g < σ l :=
    (left_core a.term.sel).trans_le (unitInterval.symm_le_symm.mpr
      (c.flat.trans a.firstLow_term.leR))
  filter_upwards [ae_fwd (ae_after c.cube)] with y hy h₀
  filter_upwards [hy,c.blocks.interior] with z hz hi
  constructor
  · intro h₁ h₂
    have hu : Ioi (σ l) ≤ᵐ[volume] outSet h y z := by
      filter_upwards [hz] with w hw ht
      by_contra hn
      exact h₂.not_gt ((hw h₀ h₁ (hq.trans ht) (.inr (.inr ht))).mp hn).1
    have he := len_ae hu
    rw [length,unitInterval.coe_symm_eq,sub_sub_cancel] at he
    exact he
  intro h₁
  rw [← length]
  refine len_ae (show Ioi (p.lo z) ≤ᵐ[volume] outSet h y z from ?_)
  filter_upwards [hz] with w hw ht
  by_contra hn
  exact (show p.lo z<w from ht).not_gt
    ((hw h₀ (hq.trans h₁) ((hq.trans_le (hi h₁).1).trans ht) (.inr (.inl h₁))).mp hn).2.2

lemma depth_integral (hy : ∀ᵐ z:I, σ l<z → 1-(p.lo z:ℝ)≤D h y z)
    (n : ℕ) (hd : σ l ≤ d) (he : Large.Boundary p l d)
    (hn : 1-(d:ℝ)≤n*bCut f) :
    (1-(d:ℝ))^2/2+(1-(d:ℝ))*bCut f/2 ≤ ∫ z in Ioo d 1, D h y z := by
  induction n generalizing d with
  | zero =>
    have hd' : d = 1 := le_antisymm d.2.2 (show (1:ℝ)≤d by simpa using hn)
    rw [hd'];simp
  | succ n ih =>
    rcases (show d≤1 from d.2.2).eq_or_lt with hh|hh
    · rw [hh];simp
    obtain ⟨r,k,hk⟩ := Large.next_block c.blocks hd he hh
    push_cast at hn
    have hr := ih (hd.trans k.span.le) k.next (by linarith only [hn,hk])
    have hi := d_int c.meas y
    have hl : (∫ _z in Ioo d r, 1-(d:ℝ)) ≤ ∫ z in Ioo d r, D h y z := by
      refine setIntegral_mono_on_ae (integrable_const _) hi.integrableOn measurableSet_Ioo ?_
      filter_upwards [hy,k.on] with z hz ho hv
      have he := hz (hd.trans_lt hv.1)
      rw [(ho hv.1 hv.2).1] at he
      exact he
    rw [setIntegral_const,smul_eq_mul,massIoo k.span.le] at hl
    rw [split_interval hi k.span.le r.2.2]
    refine le_trans (le_of_eq ?_) (add_le_add hl hr)
    rw [← hk]
    ring

lemma prefix_cost :
    ∀ᵐ y:I, lowerCut g<y → ∀ w:I, l≤w → lowerCut g≤σ w →
      (l:ℝ)*w-(l:ℝ)^2/2+(l:ℝ)*bCut f/2 ≤ ∫ z in Ioo (σ w) 1, D h y z := by
  filter_upwards [depth a c] with y hy hy' w hw hw'
  have hu := hy hy'
  obtain ⟨n,hn⟩ := exists_nat_gt ((l:ℝ)/bCut f)
  have he : Large.Boundary p l (σ l) := Eventually.of_forall fun _ h h' => (h.not_gt h').elim
  have hl : 1-(σ l:ℝ)=l := by simp
  have hv := depth_integral a c (hu.mono fun _ h => h.2) n le_rfl he
    (by rw [hl];exact ((div_lt_iff₀ a.active.bpos).mp hn).le)
  rw [hl] at hv
  have hi := d_int c.meas y
  have he' : (∫ _z in Ioo (σ w) (σ l), (l:ℝ)) ≤ ∫ z in Ioo (σ w) (σ l), D h y z := by
    refine setIntegral_mono_on_ae (integrable_const _) hi.integrableOn measurableSet_Ioo ?_
    filter_upwards [hu] with z hz ht
    exact hz.1 (hw'.trans_lt ht.1) ht.2
  have hw₀ := unitInterval.symm_le_symm.mpr hw
  rw [setIntegral_const,smul_eq_mul,massIoo hw₀] at he'
  rw [split_interval hi hw₀ (σ l).2.2]
  refine le_trans (le_of_eq ?_) (add_le_add he' hv)
  rw [unitInterval.coe_symm_eq,unitInterval.coe_symm_eq]
  ring

#print axioms prefix_cost

end Colouring.Continuum.OneFlat
