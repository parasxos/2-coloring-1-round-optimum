module

public import TreeEulerAverage
public import SharpEulerHigh

@[expose] public section


/-! R10. The full Euler interface bound on the actual first residual.
Both terms use the same parent with its original intermediate ranks. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Mark
open ZPlateau Hessian Strip Large
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

def highRate (g : Rule) (l : I) := max 0
  ((height g l+Large.gap g)*(u g+height g l-β g l) -
    Euler.rawEll (Large.gap g) (height g l) (β g l)*β g l)

include a b c
theorem high_average (hd : 2*Large.gap g ≤ β g l) :
    (∫ v in (Strip.J g l \ arm g l) ×ˢ Strip.band g, column g h l v) ≤
      Large.gap g*((height g l+Large.gap g)*β g l*(u g+height g l-β g l) +
        highRate g l*Arms.avg g l (R g l)) := by
  let t := height g l+Large.gap g
  let L := u g+height g l-β g l
  let f₀ := Euler.rawEll (Large.gap g) (height g l) (β g l)
  let A := Arms.avg g l (R g l)
  have hc : 0 < Large.gap g := lt_trans (show 0 < bCut f from a.active.bpos) c.width
  have ht := add_pos c.pos hc
  have hv := (Bounded.const f₀).mul (w_bd a.flat.meas l)
  have he := column_average a.term.sel (band_of_high _ _) (column_bd g l c.blocks.meas)
    ((Bounded.const _).sub hv) (high_column a b c hd)
  rw [integral_sub (integrable_const _) hv.int.integrableOn,setIntegral_const,smul_eq_mul,
    integral_const_mul,w_integral a.flat.meas,high_size a c] at he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
  have h₁ := Arms.avg_bound a c (R_bd a.flat.meas l)
    ((R_anti a.flat.meas a.flat.alt l).antitoneOn _)
  have h₂ : (∫ y in Arms.H g l t, R g l y) = t*A := (mul_div_cancel₀ _ ht.ne').symm
  have h₃ : 0 ≤ A := div_nonneg (integral_nonneg (fun _ => R_nn _ _ _)) ht.le
  have h₄ : (t*L-f₀*β g l)*A ≤ highRate g l*A :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) h₃
  have h₅ := mul_le_mul_of_nonneg_left h₁ (raw_ell_nn a c hd)
  rw [h₂]
  change L*(t*β g l+t*A)-f₀*_ ≤ t*β g l*L+highRate g l*A
  change f₀*(β g l*A) ≤ _ at h₅
  linarith only [h₄,h₅]

theorem euler_upper (ha : height g l+Large.gap g ≤ α g l) (hd : 2*Large.gap g ≤ β g l) :
    interface g h l ≤ Large.gap g*((height g l+Large.gap g)*β g l*
      (u g+height g l-β g l+2*Large.gap g)+
        Euler.rawCost (u g) (Large.gap g) (height g l) (α g l) (β g l)
          (Arms.E g l) (Arms.avg g l (R g l))) := by
  have hl := low_average a c ha hd b
  have hh := high_average a b c hd
  have hs : (Strip.J g l \ arm g l) ×ˢ Strip.band g =
      (Strip.J g l ×ˢ Strip.band g) \ (arm g l ×ˢ Strip.band g) := by
    ext v
    simp only [mem_prod,Set.mem_sdiff]
    tauto
  rw [hs,setIntegral_sdiff ((Arms.H_meas ..).prod measurableSet_Ioo)
    (column_bd g l c.blocks.meas).int.integrableOn
    (show arm g l ×ˢ Strip.band g ⊆ Strip.J g l ×ˢ Strip.band g from fun _ h => ⟨h.1.1,h.2⟩)] at hh
  have hcost : Euler.rawCost (u g) (Large.gap g) (height g l) (α g l) (β g l)
      (Arms.E g l) (Arms.avg g l (R g l)) =
      highRate g l*Arms.avg g l (R g l)+armRate g l*Arms.E g l := by
    unfold Euler.rawCost highRate armRate tariff
    ring
  rw [hcost,channels g l c.blocks.meas]
  linarith only [hl,hh]

#print axioms euler_upper
end Colouring.Continuum.Residual.Mark
