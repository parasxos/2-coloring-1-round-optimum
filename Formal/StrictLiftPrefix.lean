module

public import StrictLiftPrimitive

@[expose] public section


/-! W11–W18. The full strip contribution at arbitrary signed density constant on the prefix. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Lift
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)

open Hessian (W W_false W_true)
variable {v:I→ℝ} {S T₁ T₂:Set I} {V:Pair→ℝ} {F:T→ℝ}

variable {d:I} (hv:Bounded v) {θ:ℝ} (ht:∀ᵐ x:I,σ l<x→v x=θ)
include a b c hv ht
theorem moving_total (U:ℝ) (N:ℕ) (hd:σ l ≤ d) (he:Boundary p l d)
    (hn:1-(d:ℝ) ≤ N*bCut f) :
    let z:=mass v (Strip.band g)
    gain v (piece g h 1) (U+z)-gain v (piece g h d) (U+z) =
      primitive U z (mass v (tailSet g 1))-primitive U z (mass v (tailSet g d))+
      ((1-(d:ℝ))*θ)*stripMove U z (bCut f*θ) := by
  intro z
  induction N generalizing d with
  | zero =>
    have hd' : d=1 := le_antisymm d.2.2 (show (1:ℝ)≤d by simpa using hn)
    rw [hd'];simp
  | succ N ih =>
    rcases (show d≤1 from d.2.2).eq_or_lt with h|h
    · rw [h];simp
    obtain ⟨r,k,hk⟩ := next_block c.blocks.blocks hd he h
    have hu:=move_cost a b c k hv U
    have hw : mass v (Ioo d r)=bCut f*θ := by
      have hh : ∀ᵐ x:I,x∈Ioo d r→v x=θ := ht.mono fun _ hx h=>hx (hd.trans_lt h.1)
      rw [mass,setIntegral_congr_ae measurableSet_Ioo (g:=fun _ =>θ) hh,
        setIntegral_const,smul_eq_mul,massIoo k.span.le,hk]
    dsimp only at hu
    rw [hw] at hu
    push_cast at hn
    have h₀:=ih (hd.trans k.span.le) k.next (by linarith only [hn,hk])
    unfold z at *
    linarith only [hu,h₀,congrArg (fun x=>x*θ*stripMove U (mass v (Strip.band g)) (bCut f*θ)) hk]

theorem prefix_total (U:ℝ) :
    let z:=mass v (Strip.band g)
    value v (core g) (missing h) (U+z) =
      value v (breadth g l) (missing h) (U+z) +
      (primitive U z (mass v (core g))-primitive U z (mass v (breadth g l)))+
      ((l:ℝ)*θ)*stripMove U z (bCut f*θ) := by
  intro z
  have he:Boundary p l (σ l) := Eventually.of_forall fun _ h h' => (h.not_gt h').elim
  have hx : 1-(σ l:ℝ)=l := by simp
  have hu:=moving_total a b c hv ht U n le_rfl he (by rw [hx,c.depth])
  have hm : mass v (tailSet g 1)=mass v (core g) := by
    apply setIntegral_congr_set
    filter_upwards [volume.ae_ne (1:I)] with x hx
    exact ⟨And.left,fun h=>⟨h,lt_of_le_of_ne x.2.2 hx⟩⟩
  dsimp only at hu
  rw [actual hv c.blocks.meas,hm,hx,gain,alone c.blocks.meas,both_hits hv c.blocks.meas] at hu
  unfold z
  change _ - value v (breadth g l) (missing h) _ = _ - primitive _ _ (mass v (breadth g l))+_ at hu
  linarith only [hu]

#print axioms prefix_total


end Colouring.Continuum.Residual.Arms.Lift
