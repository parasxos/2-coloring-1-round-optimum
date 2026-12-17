module

public import SharpChildProject

@[expose] public section


/-! W10. Convert projected lengths, area losses and the upper
correction into the same length units as the shell inequality. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Residual.Localize.Child
variable {f : Rule} {r : I} {d z F J A B P : ℝ}

def EdgeTest (f:Rule) (r:I) (p:ℝ) :=
  (q f-r-topLength (flipOuter f))*(plateauCut f-q f) ≤ total f ∧
  (t f-r < plateauLength f → upperCut (flipOuter f)=plateauCut (flipOuter f)) ∧
  (t f-r < plateauLength f → q f-r < plateauLength (flipOuter f) → plateauLength f≤p) ∧
  excess f r ≤ plateauLength (flipOuter f)*(max (plateauLength f-(t f-r)) 0*
    (upperCut (flipOuter f)-t f)-plateauLength f*(topLength f-(t f-r))+total (flipOuter f))

lemma scaled_edge (ha : Alternating f) (hn : volume (Action.hiC f) ≠ 0)
    (hu : q f ≤ upperCut f)
    (hd : 0<d) (hz : d*(1-(r:ℝ))=1-z)
    (hF : d*(t f-r)=F) (hJ : d*(q f-r)=J)
    (hA : d^2*total f=A) (hB : d^2*total (flipOuter f)=B)
    (he : EdgeTest f r (P/d)) :
    Edge z F J A B P (d*plateauLength f) (d*plateauLength (flipOuter f))
      (d*topLength f) (d*topLength (flipOuter f)) (d^3*excess f r) := by
  obtain ⟨hc,hm,hp,hx⟩ := he
  subst F J A B
  refine ⟨mul_pos hd (sub_pos.mpr (plateau_ne_one ha hn)),mul_le_mul_of_nonneg_left
    (sub_le_sub_left (upper_le_plateau f) _) hd.le,?_,?_,?_,?_,?_⟩
  · unfold topLength
    linarith only [mul_le_mul_of_nonneg_left hu hd.le,hz]
  · unfold plateauLength
    linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg d),congrArg
      (fun t => t*(d*(q f-r)-d*topLength (flipOuter f))) hz]
  · intro hh
    exact congrArg (fun t => d*(1-t)) (hm (lt_of_mul_lt_mul_left hh hd.le))
  · intro hh hl
    exact (mul_le_mul_of_nonneg_left (hp (lt_of_mul_lt_mul_left hh hd.le)
      (lt_of_mul_lt_mul_left hl hd.le)) hd.le).trans_eq (mul_div_cancel₀ _ hd.ne')
  have hh : max (d*plateauLength f-d*(t f-r)) 0=d*max (plateauLength f-(t f-r)) 0 := by
    rw [mul_max_of_nonneg _ _ hd.le,mul_zero,mul_sub d (plateauLength f) (t f-r)]
  rw [hh,show 1-z-d*(t f-r)-d*topLength (flipOuter f)=d*(upperCut (flipOuter f)-t f) by
    unfold topLength;linarith only [hz]]
  linarith only [mul_le_mul_of_nonneg_left hx (pow_nonneg hd.le 3)]

lemma stem_flat (ha:Alternating f) (hs:Stem f r) :
    ∀ᵐ z:I, z<r → upperTrace f z ≤ lowerCut f := by
  filter_upwards with z
  intro hz
  by_contra! h
  obtain ⟨y,hy,hh⟩ := hs (upperTrace f z) h
  exact hh.not_ge (upperTrace_mono ha (hz.trans hy).le)

#print axioms scaled_edge
end Colouring.Continuum.WeightedLayer
