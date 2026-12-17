module

public import TreeEulerMarker
public import StrictEulerBasic

@[expose] public section


/-! R10. The four exterior rectangles contribute constants. Only the
pairs HH, HX and XX can involve a free decision. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Mark
open ZPlateau Hessian Strip Large
open Collapse (Bounded)

variable {g h : Rule}
abbrev high (g : Rule) := Ioi (lowerCut g)
abbrev low (g : Rule) := Iio (small g)
abbrev before (g : Rule) := Iio (lowerCut g)

def HH (g h : Rule) (p : Pair) := -N h p.1 p.2*outX g h p
def HX (g h : Rule) (p : Pair) := (q g-2*outX g h p)*N h p.1 p.2
def XX (g h : Rule) (p : Pair) :=
  (2*q g-3*outX g h p)*(N h p.1 p.2-inX g h p)+(3*q g-4*outX g h p)*inX g h p

lemma HH_bd (g : Rule) (hh : Measurable h) : Bounded (HH g h) :=
  by unfold HH; simpa only [neg_one_mul] using (((Bounded.const (-1)).mul (N_bd hh)).mul (outX_bd g hh))

lemma HX_bd (g : Rule) (hh : Measurable h) : Bounded (HX g h) :=
  ((Bounded.const _).sub ((Bounded.const _).mul (outX_bd g hh))).mul (N_bd hh)

lemma XX_bd (g : Rule) (hh : Measurable h) : Bounded (XX g h) :=
  (((Bounded.const _).sub ((Bounded.const _).mul (outX_bd g hh))).mul
    ((N_bd hh).sub (inX_bd g hh))).add
      (((Bounded.const _).sub ((Bounded.const _).mul (outX_bd g hh))).mul (inX_bd g hh))

def regions (g h : Rule) (p : Pair) :=
  (low g ×ˢ before g).indicator (fun _ => Large.gap g*q g) p +
  (low g ×ˢ Strip.band g).indicator (fun _ => (1-t g)*q g) p +
  (before g ×ˢ high g).indicator (fun _ => Large.gap g) p +
  (Strip.band g ×ˢ high g).indicator (1:Pair→ℝ) p +
  (high g ×ˢ high g).indicator (HH g h) p +
  (high g ×ˢ Strip.band g).indicator (HX g h) p +
  (Strip.band g ×ˢ Strip.band g).indicator (XX g h) p

lemma split_rank (hg : Selected g) : ∀ᵐ x:I,
    (x∈low g ∧ x∈before g ∧ x∉Strip.band g ∧ x∉high g) ∨
    (x∉low g ∧ x∈before g ∧ x∈Strip.band g ∧ x∉high g) ∨
    (x∉low g ∧ x∉before g ∧ x∉Strip.band g ∧ x∈high g) := by
  filter_upwards [volume.ae_ne (small g),volume.ae_ne (lowerCut g)] with x he hf
  rcases lt_or_gt_of_ne he with hl|hl
  · have hh := hl.trans_le hg.orient
    exact .inl ⟨hl,hh,fun h => hl.not_gt h.1,hh.not_gt⟩
  rcases lt_or_gt_of_ne hf with hr|hr
  · exact .inr (.inl ⟨hl.not_gt,hr,⟨hl,hr⟩,hr.not_gt⟩)
  exact .inr (.inr ⟨hl.not_gt,hr.not_gt,fun h => hr.not_gt h.2,hr⟩)

set_option maxHeartbeats 800000 in
lemma partition (hg : Selected g) (k : Pins g h) : payout g h =ᵐ[volume] regions g h := by
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (split_rank hg),
    measurePreserving_snd.quasiMeasurePreserving.ae (split_rank hg),
    k.low,k.above,k.below,k.through,k.high] with p hx hy hl ha hb ht hh
  have h₀ : small g < p.1 ∨ p.1 ∈ low g := by
    rcases hx with h|h|h
    · exact .inr h.1
    · exact .inl h.2.2.1.1
    exact .inl (hg.orient.trans_lt h.2.2.2)
  have he (hx : p.1 ∈ low g) (hy : p.2 ∈ before g) := hl hx hy
  have hf (hx : p.1 ∈ before g) (hy : p.2 ∈ high g) := ha hx hy
  have hi (hx : p.1 ∉ low g) (hy : p.2 ∈ low g) := hb (h₀.resolve_right hx) hy
  have hk (hx : p.1 ∉ low g) (hy : p.2 ∈ Strip.band g) := ht (h₀.resolve_right hx) hy
  have hm (hx : p.1 ∈ high g) := hh hx
  rcases hx with ⟨x₀,x₁,x₂,x₃⟩|⟨x₀,x₁,x₂,x₃⟩|⟨x₀,x₁,x₂,x₃⟩ <;>
    rcases hy with ⟨y₀,y₁,y₂,y₃⟩|⟨y₀,y₁,y₂,y₃⟩|⟨y₀,y₁,y₂,y₃⟩
  all_goals
    simp only [payout,centered,sides,localPay,mark,regions,HH,HX,XX,Set.indicator,mem_prod,
      x₀,x₁,x₂,x₃,y₁,y₂,y₃,and_true,and_false,
      ite_false,ite_true,Pi.one_apply]
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := he x₀ y₁; rw [h₁,h₂,h₃,h₄];ring
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := he x₀ y₁; rw [h₁,h₂,h₃,h₄];ring
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := hf x₁ y₃; rw [h₁,h₂,h₃,h₄];ring
  · obtain ⟨h₁,h₂⟩ := hi x₀ y₀; rw [h₁,h₂];ring
  · rw [hk x₀ y₂];ring
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := hf x₁ y₃; rw [h₁,h₂,h₃,h₄];ring
  · obtain ⟨h₁,h₂⟩ := hi x₀ y₀; rw [h₁,h₂];ring
  · rw [hk x₀ y₂,hm x₃];ring
  · rw [hm x₃];ring

#print axioms partition
end Colouring.Continuum.Residual.Mark
