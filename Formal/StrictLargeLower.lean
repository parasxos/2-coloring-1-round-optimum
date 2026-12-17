module

public import StrictOneFlatInitial
public import LargeVolume
public import DeleteEqual
public import StrictP2Zero

@[expose] public section


/-! A12. The contribution of two deleted low ranks is exact on the flat class. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Hessian Strip Colouring.Tree Removal
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))


lemma flat_charge (c : FlatLow g s) (hx : 0<x) (hx' : x<s) (hy : 0<y) (hy' : y<s) :
    Tree.outgoing (event g) (x,y) = 1-q g ∧
    (∫ z, bits g (x,y,z)*Tree.outgoing (event g) (y,z)) = 0 := by
  constructor
  · rw [Tree.outgoing,q,← ResetData.length (lowerCut g)]
    apply measureReal_congr
    filter_upwards [volume.ae_ne (lowerCut g)] with z hz
    rcases lt_or_gt_of_ne hz with h|h
    · exact iff_of_false (Bool.eq_false_iff.mp (c.low_bit hx' hy h)) h.not_gt
    exact iff_of_true (c.low_full hx hy' h) h
  apply integral_eq_zero_of_ae
  filter_upwards [volume.ae_ne (lowerCut g)] with z hz
  rcases lt_or_gt_of_ne hz with h|h
  · exact mul_eq_zero_of_left (W_false (Bool.eq_false_iff.mp (c.low_bit hx' hy h))) _
  exact mul_eq_zero_of_right _ (after_zero_above c.alt ((c.trace hy hy').trans_lt h) 0)

include a b
lemma flat_payoff :
    (∫ p in block (lowerCut (flipOuter g)), Removal.payoff g 1 p) = (t g)^2 * (1-t g*q g) := by
  let c := OneFlat.flat a b
  have he : (∫ p in block (lowerCut (flipOuter g)), Removal.payoff g 1 p) =
      (∫ _p in block (lowerCut (flipOuter g)), 1-t g*q g) := by
    refine setIntegral_congr_ae (bm _) ?_
    have h : ∀ᵐ x:I, 0<x ∧ x ≠ lowerCut (flipOuter g) := by
      filter_upwards [volume.ae_ne (0:I),volume.ae_ne (lowerCut (flipOuter g))] with x hx he
      exact ⟨lt_of_le_of_ne x.2.1 hx.symm,he⟩
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae h,
      measurePreserving_snd.quasiMeasurePreserving.ae h] with p hx hy hs
    have hu := lt_of_le_of_ne (α := I) hs.1 hx.2
    have hv := lt_of_le_of_ne (α := I) hs.2 hy.2
    obtain ⟨ho,hr⟩ := flat_charge c hx.1 hu hy.1 hv
    have hi : Tree.incoming (event g) p = 1-t g := (flat_charge c.flip hy.1 hv hx.1 hu).1
    have hl : (∫ z, bits g (z,p.1,p.2)*Tree.incoming (event g) (z,p.1)) = 0 :=
      (flat_charge c.flip hy.1 hv hx.1 hu).2
    rw [Removal.payoff,hi,show Tree.outgoing (event g) p = _ from ho,hl,hr]
    ring
  rw [he,setIntegral_const,smul_eq_mul,block,vprod,int_len,pow_two];rfl

theorem retained_score :
    let r := retained (event g) (lowerCut (flipOuter g))
    M (event g) - J (event g) = M r-J r + t g*(1-(t g)^2) - (t g)^2*(1-t g)^2 +
      (t g)^2*((q g-t g)*ZPlateau.u g-area f) := by
  let c := OneFlat.flat a b
  have ht : 2*t g < 1 := by
    have hh : t g ≤ q g := c.leL
    have hh' : q g+t g<1 := c.gap
    linarith
  have hp := no_peak_of c.alt (a.term.sel.response.mono (fun _ hx => hx.mp))
    (s:=lowerCut (flipOuter g)) (show 2*t g ≤ 2-1 by linarith)
  have he := pair_deletion c.meas a.term.sel.best hp
  have hz : P₂ g (lowerCut (flipOuter g)) = 0 :=
    P₂_zero a.term.sel c.leL (Eventually.of_forall fun x hx => c.cap x (lt_of_lt_of_le hx c.leL))
  dsimp only at he ⊢
  rw [one_mul,one_mul,mul_one,a.term.sel.euler,flat_payoff a b,hz,OneFlat.core_score a b,
    ← a.t_eq,← a.q_eq,← a.u_eq,ZPlateau.u] at he
  rw [he]
  unfold ZPlateau.u t q
  ring

#print axioms flat_payoff
#print axioms retained_score

end Colouring.Continuum.Large
