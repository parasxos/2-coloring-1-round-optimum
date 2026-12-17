module

public import StrictEulerFund

@[expose] public section


/-! R10. Integrate the nonrectangular part of each arm and transfer the first loss by Fubini. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)


include a c

lemma mass_col (hy:y∈J g l) :
    (∫ x in rightSet g l,centralTrace g l (x,y)) = α g l - nA g l y := by
  have hm := fullRows_meas (central_bd a.flat.meas l) (lowerCut g) (σ l)
  have he : (∫ x in F g l,centralTrace g l (x,y)) = ∫ _ in F g l,(1:ℝ) := by
    refine setIntegral_congr_fun hm fun x hx => ?_
    have hh := row_full a.flat.alt hx hy
    simp [centralTrace,hh]
  erw [setIntegral_congr_set (right_eq a c),setIntegral_sdiff hm
    ((central_bd a.flat.meas l).comp (measurable_id.prodMk measurable_const)).int.integrableOn
    (show F g l⊆ J g l from fun _ h => h.1),he,setIntegral_const,smul_eq_mul,mul_one]
  erw [α,nA,show (∫ x in J g l,centralTrace g l (x,y)) =
    col (lowerCut g) (σ l) (centralTrace g l) y from rfl,show volume.real (F g l)=rows g l from rfl]
  ring

lemma mass_row (hx:x∈J g l) :
    (∫ y in leftSet g l,centralTrace g l (x,y)) = β g l - M g l x := by
  have hm := fullCols_meas (central_bd a.flat.meas l) (lowerCut g) (σ l)
  have he : (∫ y in FC g l,centralTrace g l (x,y)) = ∫ _ in FC g l,(1:ℝ) := by
    refine setIntegral_congr_fun hm fun y hy => ?_
    have hh : threshold g (x,y)<σ l := row_full (i:=lowerCut g) (l:=l) (x:=y) (y:=x)
      a.flat.flip.alt hy hx
    simp [centralTrace,hh]
  erw [setIntegral_congr_set (left_eq a c),setIntegral_sdiff hm
    ((central_bd a.flat.meas l).comp (measurable_const.prodMk measurable_id)).int.integrableOn
    (show FC g l⊆ J g l from fun _ h => h.1),he,setIntegral_const,smul_eq_mul,mul_one]
  erw [β,M,show (∫ y in J g l,centralTrace g l (x,y)) =
    row (lowerCut g) (σ l) (centralTrace g l) x from rfl,show volume.real (FC g l)=cols g l from rfl]
  ring

def overlap (g:Rule) (l x:I) := ∫ y in leftSet g l,centralTrace g l (x,y)*leftCost g l y
def A₀ (g:Rule) (l:I) := ∫ y in leftSet g l,leftCost g l y
def B₀ (g:Rule) (l:I) := ∫ x in rightSet g l,rightCost g l x

omit c in
lemma joint_int : Integrable (fun p:Pair => centralTrace g l p*leftCost g l p.2)
    ((volume.restrict (rightSet g l)).prod (volume.restrict (leftSet g l))) := by
  rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  exact ((central_bd a.flat.meas _).mul ((left_bd a.flat.meas _).comp measurable_snd)).int.integrableOn

lemma joint : (∫ x in rightSet g l,overlap g l x) =
    (α g l-height g l)*A₀ g l-paidL g l := by
  unfold overlap
  rw [integral_integral_swap (f:=fun x y => centralTrace g l (x,y)*leftCost g l y)
    (joint_int a)]
  unfold A₀ paidL
  rw [← integral_const_mul,← integral_sub ((left_bd a.flat.meas l).int.const_mul _).integrableOn
    (((nA_bd a.flat.meas l).sub (Bounded.const _)).mul (left_bd a.flat.meas l)).int.integrableOn]
  refine setIntegral_congr_fun (H_meas _ _ _) fun y hy => ?_
  rw [integral_mul_const,mass_col a c hy.1]
  ring

#print axioms joint


end Colouring.Continuum.Residual.Arms
