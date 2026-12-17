module

public import SharpChecker
public import TreeBoxBasic

@[expose] public section


/-! No assumption that the intervals contain solutions is used to
select the trial parameters. At each step the old box must enclose
the same correction T. Consequently it can serve as its own upper
estimate in the absorption theorem. -/

namespace Colouring.Sharp.Cover
open Colouring.Dyadic Box

variable {W Δ δ X R Λ U : Box} {w D d A B T γ r R' Λ' : ℝ} {a : FirstData}

private theorem steps_sound (bad : BadContact w D d A B T γ r)
    (ha : FirstSound a w D d A B T γ) (hw : W.Holds w) (hD : Δ.Holds D)
    (hd : δ.Holds d) (ready : a.ready = true)
    (hx : X.Holds (min (A+B) ((1-2*w)*D))) (hr : R.Holds R') (hl : Λ.Holds Λ')
    (hr₀ : 0 ≤ R') (hr₁ : r ≤ R'*T)
    (hm : ∀ Z : ℝ, T ≤ Z*D^2 →
      resetMargin (1-d) d (w+D/2) (w-D/2) (w+D/2-d) (w-D/2-d)
        (min (A+B) ((1-2*w)*D)) γ R' Z Λ' ≤ 0)
    (hu : U.Holds T) (n : ℕ) (h : steps a W Δ δ X R Λ U n) : False := by
  induction n generalizing U with
  | zero => contradiction
  | succ n ih =>
    let q := w+D/2
    let t := w-D/2
    let K := 1-2*w+d
    let z := stepValue q t d A B R' T
    let Z := absorbed K d z
    let v := theta a.K δ Δ a.C a.Cp R a.E a.h a.B a.c U
    let b := bound a.K δ v
    have hz : v.Holds z := by
      unfold z stepValue
      dsimp only
      rw [show 1-q-t = 1-2*w by unfold q t; ring,show q-t = D by unfold q t; ring]
      exact theta_sound ha.K hd hD ha.C ha.Cp hr ha.E ha.h ha.B ha.c hu
    have hZ : b.Holds Z := bound_sound ha.K hd hz
    rw [steps,Bool.and_eq_true] at h
    obtain ⟨hhi,hlo⟩ := ha.ready ready
    have ht : T ≤ Z*D^2 :=
      bad.step hhi hlo R' T hr₀ hr₁ le_rfl (hz.below one_holds h.1)
    have hu' := hu.cap (hZ.mul hD.sq) ht
    rcases Bool.or_eq_true_iff.mp h.2 with he|he
    · exact hu'.not_empty he
    · split at he
      · exact (margin_sound hw hD ha.τ hd ha.q ha.t ha.c ha.h hx ha.γ hr hZ hl).pos he
          |>.not_ge (hm _ ht)
      · exact ih hu' he

theorem close_sound {s j : Box} {s' j' : ℝ}
    (bad : BadContact w D d A B T γ r)
    (ha : FirstSound a w D d A B T γ) (hw : W.Holds w) (hD : Δ.Holds D)
    (hd : δ.Holds d) (ready : a.ready = true)
    (hs : s.Holds s') (hj : j.Holds j') (n : ℕ) (h : close a W Δ δ s j n) : False := by
  let q := w+D/2
  let t := w-D/2
  let K := 1-2*w+d
  let E := A+B
  let X' := min E ((1-2*w)*D)
  let ε' := X'/(K*s')
  let L' := 1+t/K
  let X := a.E.bot (a.u*Δ)
  let ε := X/(a.K*s)
  let L := 1+a.t/a.K
  let g := gain a.t j L a.E a.K ε δ Δ a.γ a.τ a.q X
  have hx : X.Holds X' := ha.E.bot (ha.u.mul hD)
  have he : ε.Holds ε' := hx.div (ha.K.mul hs)
  have hl : L.Holds L' := one_holds.add (ha.t.div ha.K)
  have h₀ : q-t = D := by unfold q t; ring
  have h₁ : 1-q-t = 1-2*w := by unfold q t; ring
  have hgap : (gap δ a.h a.q a.B a.c s Δ).Holds (trialGap q t d B s') := by
    rw [trialGap,h₀]
    exact gap_sound hd ha.h ha.q ha.B ha.c hs hD
  have hgain : g.Holds (rateValue q t d E γ s' j') := by
    unfold rateValue
    dsimp only
    rw [h₀,h₁]
    exact gain_sound ha.t hj hl ha.E ha.K he hd hD ha.γ ha.τ ha.q hx
  have hloss : (loss L ε).Holds (baseLoss q t d E s') := by
    unfold baseLoss
    dsimp only
    rw [h₀,h₁]
    exact loss_sound hl he
  simp only [close,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hS,hJ⟩,hG⟩,hE⟩,hP⟩,hstep⟩ := h
  have hs₀ := hs.pos hS
  have hj₀ := hj.pos hJ
  have hg := (hgap.pos hG).le
  have hε := he.below hl hE
  have hp := hgain.pos hP
  have hr := bad.rate s' j' hs₀ hj₀ hg hε hp
  have hr₀ := (one_div_pos.mpr hp).le
  exact steps_sound bad ha hw hD hd ready hx (one_holds.div hgain) hloss hr₀ hr
    (fun Z => bad.margin s' _ Z hs₀ hg hε hr₀ hr) ha.T n hstep

#print axioms close_sound
end Colouring.Sharp.Cover
