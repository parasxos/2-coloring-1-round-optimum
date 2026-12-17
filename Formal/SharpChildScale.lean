module

public import SharpChildShell
public import SharpChildChoice
public import TreeWeightedPlateau

@[expose] public section


/-! W10. Express the top shell inequalities in central units, retaining
the positive part of each projection excess. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Residual.Localize.Child
variable {f : Rule} {r : I} {d z F J A B a b : ℝ}

def Shell (z F J A B a b : ℝ) :=
  a<S z (max F J) → b<S z (max F J) → kw z (max F J) ≤
    ((S z (max F J)-b)*max (a-F) 0+B)/max a F +
    ((S z (max F J)-a)*max (b-J) 0+A)/max b J

private lemma scaled_piece {M c u v : ℝ} (hd : 0<d) :
    d*((M*max (u-v) 0+c)/max u v) =
    ((d*M)*max (d*u-d*v) 0+d^2*c)/max (d*u) (d*v) := by
  rw [← mul_max_of_nonneg _ _ hd.le,← mul_sub]
  have hh : max (d*(u-v)) 0 = d*max (u-v) 0 := by
    rw [mul_max_of_nonneg _ _ hd.le,mul_zero]
  rw [hh,show d*M*(d*max (u-v) 0)+d^2*c = d*(d*(M*max (u-v) 0+c)) by ring,
    mul_div_mul_left _ _ hd.ne',mul_div_assoc]

theorem shell_scaled (hf : Measurable f) (ha : Alternating f)
    (hr : r<lowerCut f) (hr' : r<lowerCut (flipOuter f))
    (hl : ∀ᵐ z:I, z<r → upperTrace f z ≤ lowerCut f)
    (hl' : ∀ᵐ z:I, z<r → upperTrace (flipOuter f) z ≤ lowerCut (flipOuter f))
    (hn : volume (Action.hiC f) ≠ 0)
    (h : ∀ w:I, Tree.actionScore (1-(r:ℝ)) f (testTop (Tree.top f) w) ≤
      Tree.actionScore (1-(r:ℝ)) f (Tree.top f))
    (hd : 0<d) (hz : d*(1-(r:ℝ))=1-z)
    (hF : d*(t f-r)=F) (hJ : d*(q f-r)=J)
    (hA : d^2*total f=A) (hB : d^2*total (flipOuter f)=B)
    (hu : d*plateauLength f=a) (hv : d*plateauLength (flipOuter f)=b) :
    Shell z F J A B a b := by
  let w := max (lowerCut f) (lowerCut (flipOuter f))
  have hw : lowerCut f ≤ w := le_max_left ..
  have hw' : lowerCut (flipOuter f) ≤ w := le_max_right ..
  have hw₀ : d*((w:ℝ)-r)=max F J := by
    rw [←hF,←hJ,max_comm,←mul_max_of_nonneg _ _ hd.le,max_sub_sub_right]
    rfl
  have hw₁ : d*(1-(w:ℝ))=S z (max F J) := by unfold S;linarith only [hw₀,hz]
  unfold plateauLength at hu hv
  intro h₁ h₂
  have hc : (w:ℝ)<plateauCut f := by
    apply lt_of_mul_lt_mul_left _ hd.le
    linarith only [hu,hw₁,h₁]
  have hc' : (w:ℝ)<plateauCut (flipOuter f) := by
    apply lt_of_mul_lt_mul_left _ hd.le
    linarith only [hv,hw₁,h₂]
  have he := mul_le_mul_of_nonneg_left (shell hf ha hr hr' hw hw' hc hc'
    (hl.mono fun _ hx h' => (hx h').trans hw) (hl'.mono fun _ hx h' => (hx h').trans hw')
    hn (h w)) hd.le
  rw [mul_add,scaled_piece hd,scaled_piece hd,hF,hJ,hu,hv,hA,hB,
    show d*(plateauCut f-w)=S z (max F J)-a by linarith only [hu,hw₁],
    show d*(plateauCut (flipOuter f)-w)=S z (max F J)-b by linarith only [hv,hw₁]] at he
  refine le_trans (le_of_eq ?_) he
  unfold kw
  linarith only [hw₀,hz]

#print axioms shell_scaled
end Colouring.Continuum.WeightedLayer
