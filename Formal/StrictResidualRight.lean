module

public import StrictResidualLeft

@[expose] public section


/-! R09. The complementary chord retains the same low mark price as the first chord. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (hl : edge g<σ l)


def raw (g:Rule) (l:I) :=
  rows g l*(β g l-height g l-Large.gap g) +
    ∫ ξ in Strip.band g, max (rows g l-u g+ri g l ξ) 0

def lastGain (g:Rule) (l y:I) :=
  (M g l y-height g l-Large.gap g)*kLength g l y +
    (kLength g l y-u g)*dA g l y + debit g l y

include a
lemma dA_int (l:I) (y:I) :
    (∫ ξ in Strip.band g, 1-centralTrace g l (y,ξ)) = dA g l y := by
  have hi : Integrable (fun ξ:I => centralTrace g l (y,ξ)) volume :=
    ((central_bd a.flat.meas l).comp (measurable_const.prodMk measurable_id)).int
  rw [integral_sub (integrable_const _) hi.integrableOn,
    setIntegral_const,smul_eq_mul,mul_one,band_mass a.term.sel]
  rfl

include hl
lemma last_estimate (hd : Large.gap g ≤ u g) (hp : 0<rows g l) (hy : y∈J g l) :
    lastGain g l y ≤ max (raw g l) 0 / β g l * M g l y := by
  let T := kLength g l y
  let B := β g l
  let p := rows g l
  let K := fun ξ:I => 1-centralTrace g l (y,ξ)
  let Y := fun ξ:I => max (p-u g+ri g l ξ) 0
  let D := fun ξ:I => bill g l (y,ξ)
  have hg := a.flat.meas
  have hi : Integrable K volume := (Bounded.one.sub ((central_bd hg _).comp
    (measurable_const.prodMk measurable_id))).int
  have hd' : Integrable D volume :=
    ((bill_bd hg _).comp (measurable_const.prodMk measurable_id)).int
  have hy' : Integrable Y volume :=
    ((integrable_const _).add (ri_bd hg l).int).sup (integrable_const _)
  have ht := T_nn g l y
  have ht' := k_rows a.flat.meas a.flat.alt hy.2
  have hb : (∫ ξ in Strip.band g, p*((T-u g)*K ξ+D ξ)) ≤
      ∫ ξ in Strip.band g, Y ξ*T := by
    refine setIntegral_mono_on_ae ((((hi.const_mul _).add hd').const_mul _).integrableOn)
      (hy'.mul_const _).integrableOn measurableSet_Ioo ?_
    filter_upwards [prior_cap a hl] with ξ hξ hξ'
    have h₀ : K ξ∈Icc (0:ℝ) 1 :=
      ⟨sub_nonneg.mpr (ind_box _ _).2,sub_le_self _ (ind_box _ _).1⟩
    have hu := bit_cost (x:=T-u g+ri g l ξ) (le_refl 0) h₀
    have hv : (T-u g)*K ξ+D ξ ≤ max (T-(u g-ri g l ξ)) 0 := by
      change (T-u g)*K ξ+K ξ*ri g l ξ ≤ _
      rw [show T-(u g-ri g l ξ)=T-u g+ri g l ξ by ring]
      rw [sub_zero] at hu
      linarith only [hu]
    refine (mul_le_mul_of_nonneg_left hv hp.le).trans ?_
    unfold Y
    rw [show p-u g+ri g l ξ=p-(u g-ri g l ξ) by ring]
    exact chord_pos (sub_nonneg.mpr ((hξ hξ').trans hd)) ht ht'
  rw [integral_const_mul,integral_add (hi.const_mul _).integrableOn hd'.integrableOn,
    integral_const_mul,integral_mul_const] at hb
  have hK : (∫ ξ in Strip.band g, K ξ) = dA g l y := dA_int a l y
  rw [hK] at hb
  have hm := M_pos hg (core_le a hl) y
  have hm' := M_le a hy
  have hu : (B-height g l-Large.gap g)*T+(T-u g)*dA g l y + debit g l y ≤
      max (raw g l) 0 := by
    apply le_of_mul_le_mul_left _ hp
    have hh := mul_le_mul_of_nonneg_left (le_max_left (raw g l) 0) ht
    have he := mul_le_mul_of_nonneg_right ht' (le_max_right (raw g l) 0)
    change p*((T-u g)*dA g l y+debit g l y) ≤ _ at hb
    change T*raw g l ≤ _ at hh
    unfold T at hh
    unfold raw at hh he ⊢
    unfold Y at hb
    unfold p T at hb
    unfold B T
    linarith only [hb,hh,he]
  have hw : (T-u g)*dA g l y+debit g l y ≤ Large.gap g*T := by
    have he : debit g l y ≤ u g * dA g l y := by
      rw [← hK,← integral_const_mul]
      refine setIntegral_mono_on_ae hd'.integrableOn (hi.const_mul _).integrableOn
        measurableSet_Ioo ?_
      filter_upwards [prior_cap a hl] with ξ hξ hξ'
      change K ξ * ri g l ξ ≤ _
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((hξ hξ').trans hd) (sub_nonneg.mpr (ind_box _ _).2)
    unfold T
    linarith only [he,mul_le_mul_of_nonneg_right (dA_range a l y).2 ht]
  have hh : 0≤height g l := sub_nonneg.mpr hl.le
  apply interpolate hm hm' (le_max_right _ _)
  · intro h
    have he : M g l y ≤ 0 := hm'.trans_eq h
    unfold lastGain
    unfold T at hw
    linarith only [hw,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (he.trans hh)) ht]
  unfold lastGain
  unfold T B at hu
  unfold T at hw
  linarith only [mul_le_mul_of_nonneg_left hu hm,mul_nonneg (sub_nonneg.mpr hm')
    (show 0≤(height g l+Large.gap g)*kLength g l y -
      ((kLength g l y-u g)*dA g l y+debit g l y) by linarith only [hw,mul_nonneg hh ht])]

#print axioms last_estimate


end Colouring.Continuum.Residual
