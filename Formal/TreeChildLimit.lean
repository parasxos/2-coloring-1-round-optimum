module

public import TreeChildEnds

@[expose] public section


/-! W03. The limits of the two trace lengths along regular ranks.
The constant values are thus the actual full-column and full-row lengths. -/
open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large Hessian
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l : I} {p : Blocks} {n : ℕ} {r : ℝ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n) (u : Phase g h l r)

private lemma limit_cap {S J:Set I} {F:ℕ → I → ℝ} {w:ℝ}
    (hs : MeasurableSet S) (hj : S ⊆ J)
    (hf : ∀ n, Bounded (F n)) (ht : ∀ n y, F n y ∈ Icc (0:ℝ) 1)
    (hl : ∀ᵐ y:I, y∈S → ∀ᶠ n in atTop,F n y=1)
    (he : ∀ n,(∫ y in J,F n y)=w) : volume.real S ≤ w := by
  have hh : Tendsto (fun n => ∫ y in S,F n y) atTop (𝓝 (∫ _ in S,(1:ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    · exact fun n => (hf n).meas.aestronglyMeasurable
    · exact integrable_const _
    · intro n
      filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (ht n x).1]
      exact (ht n x).2
    rw [ae_restrict_iff' hs]
    filter_upwards [hl] with x hx h
    exact tendsto_nhds_of_eventually_eq (hx h)
  rw [setIntegral_const,smul_eq_mul,mul_one] at hh
  apply le_of_tendsto' hh
  intro n
  exact (setIntegral_mono_set (hf n).int.integrableOn (Eventually.of_forall fun x => (ht n x).1)
    (Eventually.of_forall fun _ h => hj h)).trans_eq (he n)

include a b c u
theorem limit_values {P T : ℝ}
    (h₀ : ∀ᵐ x, x∈H g l r → P₀ g l x=P ∧ kLength g l x=T) :
    P=cols g l ∧ T=rows g l := by
  have hv : q g ≤ (σ l:ℝ)-r := by have hi := u.size; unfold Strip.L at hi;linarith
  let z : I := ⟨(σ l:ℝ)-r,(lowerCut g).2.1.trans hv,(sub_le_self _ u.pos.le).trans (σ l).2.2⟩
  have hz : z < σ l := show (σ l:ℝ)-r < σ l from sub_lt_self _ u.pos
  have hl := tiny_fill a b c u
  obtain ⟨v,hv',ht,he⟩ := sample hz (h₀.and ((ae_fwd hl).and (ae_rev hl)))
  have hI (n:ℕ) : v n∈H g l r :=
    ⟨⟨lt_of_le_of_lt (show lowerCut g ≤ z from hv) (hv' n).1,(hv' n).2⟩,(hv' n).1⟩
  have h₁ (n:ℕ) := (he n).1 (hI n)
  have hc : (l:ℝ)<t g := by
    have hh := c.pos
    change 0<1-(l:ℝ)-(1-t g) at hh
    linarith only [hh]
  constructor
  · apply le_antisymm ((h₁ 0).1.symm.trans_le (i_rows a.flat.meas a.flat.alt (hv' 0).2))
    refine limit_cap (S:=FC g l) (J:=J g l) (F:=fun n y => incomingTrace g l (v n,y))
      (fullCols_meas (central_bd a.flat.meas l) _ _) (fun _ h => h.1)
      (fun _ => (incoming_bd a.flat.meas l).comp (measurable_const.prodMk measurable_id))
      (fun _ _ => ind_box _ _) ?_ (fun n => (h₁ n).1)
    filter_upwards [ae_all_iff.mpr (fun n => (he n).2.1)] with y hy hy'
    have hlim := (center_limit (fun n => (hv' n).2) ht a.flat.meas a.flat.alt y).const_sub (1-q g)
    have ht' : 1-q g-col (lowerCut g) (σ l) (centralTrace g l) y < t g := by
      rw [hy'.2]
      change 1-q g-(1-(l:ℝ)-q g)<t g
      linarith only [hc]
    filter_upwards [hlim.eventually (gt_mem_nhds ht')] with n hn
    exact (hy n).1 (hI n) hy'.1 hn
  apply le_antisymm ((h₁ 0).2.symm.trans_le (k_rows a.flat.meas a.flat.alt (hv' 0).2))
  refine limit_cap (S:=Strip.F g l) (J:=J g l) (F:=fun n x => outgoingTrace g l (x,v n))
    (fullRows_meas (central_bd a.flat.meas l) _ _) (fun _ h => h.1)
    (fun _ => (outgoing_bd a.flat.meas l).comp (measurable_id.prodMk measurable_const))
    (fun _ _ => ind_box _ _) ?_ (fun n => (h₁ n).2)
  filter_upwards [ae_all_iff.mpr (fun n => (he n).2.2)] with x hx hx'
  have hlim := (out_limit a.flat.meas a.flat.alt (fun n => (hv' n).2) ht x).const_sub (1-q g)
  have ht' : 1-q g-row (lowerCut g) (σ l) (centralTrace g l) x < q g := by
    rw [hx'.2]
    change 1-q g-(1-(l:ℝ)-q g)<q g
    linarith only [hc,show t g≤q g from a.term.sel.orient]
  filter_upwards [hlim.eventually (gt_mem_nhds ht')] with n hn
  exact (hx n).2 hx'.1 (hI n) hn

#print axioms limit_values
end Colouring.Continuum.Residual.Arms
