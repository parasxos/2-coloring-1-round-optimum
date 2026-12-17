module

public import SharpKernelBounds
public import StrictLowFinal
public import StrictHighFinal

@[expose] public section


/-! P15. The first plateau starts at the longer lower cut. Both
traces are flat through the terminal length. There is no activity
in the low square or in the transposed low row charge. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Endpoint

open ZPlateau Hessian
variable {f g : Rule} {e X s m : I} (a : Endpoint f g e X s m)
include a

theorem pin : upperCut f = q f := a.first_cut (mixed_general a)

theorem common : FlatLow f (bRank f) := by
  let c := a.active.sel
  have hb : bRank f ≤ lowerCut (flipOuter f) := a.low.le
  have hl : ∀ᵐ i, i<bRank f → upperTrace f i=lowerCut f := by
    filter_upwards [volume.ae_ne (0:I)] with x hx h
    exact le_antisymm ((a.active.proj.r_before c x h).trans_eq a.pin)
      (lowerCut_le_upperTrace _ (lt_of_le_of_ne x.2.1 hx.symm))
  refine ⟨c.meas,c.alt,c.min,a.active.bpos,hb.trans c.orient,hb,?_,
    a.active.proj.caps.1,a.active.proj.caps.2,hl,?_⟩
  · have hh := upos c
    unfold u t q at hh
    linarith only [hh]
  refine a.active.common_low (by rw [a.top]; exact le_rfl) hl ?_
  rw [a.pin]
  exact Eventually.of_forall fun x hx => a.active.proj.caps.2 _ (hx.trans_le hb)

theorem narrow {x y : I} (hx : x<lowerCut (flipOuter f)) (hy : y<lowerCut (flipOuter f)) :
    V (flipOuter f) x + V f y < 0.05 := by
  obtain ⟨r,v,hr,hv,hr',hv',he⟩ := a.coarse (mixed_general a) hx hy
  rw [a.pin,sub_self,mul_zero,sub_zero,max_eq_left (by positivity)] at he
  suffices h : r+v < 0.05 by exact lt_of_le_of_lt (add_le_add hr' hv') h
  by_contra! h
  have hh : 0.041*(r+v)^2 ≤ (0.228*v+0.311*r)^2-0.092*r*v := by
    linarith only [sq_nonneg (0.1*v-0.17*r),sq_nonneg r,sq_nonneg v,mul_nonneg hr hv]
  linarith only [hh,he,h,mul_le_mul_of_nonneg_right h (add_nonneg hr hv)]

lemma square_bound {x y : I} (hx : x<lowerCut (flipOuter f)) (hy : y<lowerCut (flipOuter f)) :
    (upperTrace f x:ℝ)+(upperTrace (flipOuter f) y:ℝ) < 1 := by
  have he := a.narrow hx hy
  change (upperTrace f x:ℝ)-q f+((upperTrace (flipOuter f) y:ℝ)-t f) < 0.05 at he
  have hu := a.active.sel.cuts.2.2.1
  unfold u at hu
  linarith only [he,hu]

theorem zero_square_original :
    ∀ᵐ p:I×I, p.1<lowerCut (flipOuter f) → p.2<lowerCut (flipOuter f) → threshold f p = 0 := by
  filter_upwards [a.active.sel.lower_sign] with p hp hx hy
  exact le_antisymm (le_of_not_gt fun h => (a.square_bound hy hx).not_ge
    ((hp hx (hy.trans_le a.active.sel.orient)).mp h).le) (threshold _ _).2.1

theorem zero_square :
    ∀ᵐ p:I×I, p.1<lowerCut (flipOuter g) → p.2<lowerCut (flipOuter g) → threshold g p = 0 := by
  filter_upwards [a.term.sel.lower_sign,measurePreserving_fst.quasiMeasurePreserving.ae a.dual,
    measurePreserving_snd.quasiMeasurePreserving.ae a.trace] with p hp hv hr hx hy
  refine le_antisymm (le_of_not_gt fun h => ?_) (threshold _ _).2.1
  have he := (hp hx (hy.trans_le a.term.sel.orient)).mp h
  rw [hv,hr] at he
  rw [a.right] at hx hy
  exact (a.square_bound hy hx).not_ge he.le

theorem row_zero : ∀ᵐ x, x<lowerCut (flipOuter g) →
    rowCost (flipOuter g) x ≤ 0*V (flipOuter g) x := by
  filter_upwards [a.trace] with x hx hl
  rw [zero_mul,rowCost]
  apply le_of_eq
  apply integral_eq_zero_of_ae
  rw [EventuallyEq,ae_restrict_iff' measurableSet_Iio]
  filter_upwards [a.dual] with y hy hm
  rw [show flipOuter (flipOuter g) = g from rfl,hx,hy]
  rw [a.right] at hl hm
  exact max_eq_right (sub_nonpos.mpr (a.square_bound hl hm).le)

theorem no_reverse (h : area (flipOuter f)=0) : FlatLow f (lowerCut (flipOuter f)) := by
  let c := a.active.sel
  have hz := zero_area_trace (flipOuter_meas c.meas) (flipOuter_alt c.alt)
    (flipOuter_minimal c.meas c.min) h
  refine ⟨c.meas,c.alt,c.min,tpos c,c.orient,le_rfl,a.common.gap,a.common.cap,a.common.cap',
    ?_,hz.mono fun _ hx he => (hx he).2⟩
  have hl : ∀ᵐ x, x<lowerCut (flipOuter g) → rowCost g x ≤ 0*V g x := by
    filter_upwards [a.row_left,a.dual,hz] with x hx hv hh he
    have hu := hx he
    rw [a.right] at he
    have h₀ : V g x = 0 := by rw [V,hv,(hh he).2,a.t_eq];exact sub_self _
    rw [h₀,mul_zero] at hu
    rwa [zero_mul]
  filter_upwards [volume.ae_ne (0:I)] with x hx he
  obtain ⟨r,v,hr,hv,hr',_,hh⟩ := a.interval (mixed_general a) hl a.row_zero he he
  have hw : 1/3 < t f+bCut f := a.scalar.1
  have hz : 0.254 < q f-bCut f := a.scalar.2.2.1
  have hc := a.scalar.2.2.2.2.1
  rw [a.pin,sub_self,mul_zero,sub_zero,sub_zero,sub_zero,zero_mul,zero_mul,add_zero,add_zero] at hh
  have h₁ : 0.25*(v+r) ≤ max ((q f-bCut f)*v+(t f+bCut f)*r) 0 :=
    (show 0.25*(v+r) ≤ _ by
      linarith only [mul_le_mul_of_nonneg_right hw.le hr,mul_le_mul_of_nonneg_right hz.le hv,
        hr,hv]).trans (le_max_left _ _)
  have he' := (pow_le_pow_left₀ (by positivity) h₁ 2).trans (hh.trans
    (mul_le_mul_of_nonneg_right hc.le (mul_nonneg hr hv)))
  have hr₀ : r ≤ 0 := by
    by_contra! hp
    linarith only [he',sq_pos_of_pos hp,sq_nonneg v,mul_nonneg hr hv]
  refine le_antisymm ?_ (lowerCut_le_upperTrace _ (lt_of_le_of_ne x.2.1 hx.symm))
  change (upperTrace f x:ℝ) ≤ q f
  exact sub_nonpos.mp (hr'.trans hr₀)

#print axioms pin
#print axioms common
#print axioms zero_square
#print axioms no_reverse
end Colouring.Continuum.Endpoint
