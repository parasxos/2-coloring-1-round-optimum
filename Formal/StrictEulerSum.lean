module

public import StrictEulerBasic

@[expose] public section


/-! R10. Total price of the pure blocks at the marked rank, using a telescoping cubic. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Mark
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)


def series (u d e L:ℝ) := d*L*((u-2*d)*(1-u-e)-(1-2*d-e)*(L-e)/2 +(L-e)*(2*L-e)/6)

include c
lemma sum_from {G:I→ℝ} (hb:Bounded G)
    (hg:∀ᵐ x, σ l<x → G x=Large.gap g*(q g-1+(p.hi x:ℝ)-2*Large.gap g)*((p.lo x:ℝ)-q g))
    (N:ℕ) {d:I} (hd:σ l ≤ d) (he:Boundary p l d) (hn:1-(d:ℝ)≤N*bCut f) :
    (∫ x in Ioo d 1,G x) = series (q g) (Large.gap g) (bCut f) (1-(d:ℝ)) := by
  induction N generalizing d with
  | zero =>
    have hd' : d = 1 := le_antisymm d.2.2 (show (1:ℝ)≤d by simpa using hn)
    rw [hd'];simp [series]
  | succ N ih =>
    rcases (show d≤1 from d.2.2).eq_or_lt with h'|h'
    · rw [h'];simp [series]
    obtain ⟨r,k,hk⟩ := next_block c.blocks.blocks hd he h'
    have h₀ : (∫ x in Ioo d r, G x) =
        ∫ _ in Ioo d r, Large.gap g*(q g-1+(r:ℝ)-2*Large.gap g)*((d:ℝ)-q g) := by
      apply setIntegral_congr_ae measurableSet_Ioo
      filter_upwards [hg,k.on] with x hx hx' h
      rw [hx (hd.trans_lt h.1),(hx' h.1 h.2).1,(hx' h.1 h.2).2]
    push_cast at hn
    rw [split_interval hb.int k.span.le r.2.2,h₀,setIntegral_const,smul_eq_mul,massIoo k.span.le,
      ih (hd.trans k.span.le) k.next (by linarith only [hn,hk]),show (r:ℝ)=bCut f+d from eq_add_of_sub_eq hk]
    unfold series
    ring

include a b
lemma strip_sum {G:I→ℝ} (hb:Bounded G)
    (hg:∀ᵐ x, σ l<x → G x=Large.gap g*(q g-1+(p.hi x:ℝ)-2*Large.gap g)*((p.lo x:ℝ)-q g)) :
    let d:=Large.gap g
    let e:=bCut f
    (∫ x in Ioi (σ l), G x) = d*l*((q g-2*d)*(1-q g-e) -
      (1-2*d-e)*((l:ℝ)-e)/2 + ((l:ℝ)-e)*(2*(l:ℝ)-e)/6) := by
  have he : Ioi (σ l) =ᵐ[volume] Ioo (σ l) 1 := by
    filter_upwards [volume.ae_ne (1:I)] with x hx
    exact ⟨fun h => ⟨h,lt_of_le_of_ne x.2.2 hx⟩,And.left⟩
  have h₀ : Boundary p l (σ l) := Eventually.of_forall fun _ h h' => (h.not_gt h').elim
  rw [setIntegral_congr_set he,sum_from c hb hg n le_rfl h₀ (by simp [c.depth]),
    unitInterval.coe_symm_eq,sub_sub_cancel]
  rfl

#print axioms strip_sum


end Colouring.Continuum.Residual.Mark
