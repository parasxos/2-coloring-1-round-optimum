module

public import TreeGiftOffer

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Lift
open ZPlateau Strip Hessian
open WeightedLayer (Guard Stable plateauRank plateauLength TerminalData)
open Collapse (Bounded bbits)
open Colouring.Tree (weight)


variable {f:Rule} {r x y : I}


variable (d:Swap.Ready f r)
include d

/-! A low row above the plateau level has exactly the terminal tail
at every positive rank of the short interval. -/
theorem extra_tail :
    ∀ᵐ w:I,w<lowerCut f → plateauRank f<upperTrace f w →
      ∀ z:I,z∈short f r → 0<z → D f z w=1-(upperTrace f w:ℝ) := by
  have ha:=d.fit.alt
  have he:=reverse_outer.quasiMeasurePreserving.ae
    (d.bitR.and (show ∀ᵐ v:T,_ from d.fit.response))
  rw [Measure.volume_eq_prod] at he
  obtain ⟨y,hy,_,hr,h₀⟩:=choose_rank d.fit.top (d.regular.and (Measure.ae_ae_of_ae_prod he))
  have hs:=outer_degree (hr hy).1 d.fit.meas d.fit.plateau
  filter_upwards [ae_rev h₀,full_late ha d.fit.response] with w hw hn hq hL z hz hp
  apply degree_tail d.fit.meas
  filter_upwards [hn hq,volume.ae_ne (upperTrace f w)] with i hi hi'
  refine ⟨fun h => ?_,fun h => WeightedLayer.Segment.any_full ha hp (hi h)⟩
  by_contra ht
  have hh:=lt_of_le_of_ne (le_of_not_gt ht) hi'
  obtain ⟨m,hm,hm',⟨he₁,he₂⟩,hd⟩:=choose_rank (max_lt hL hh) (hw.and hs)
  have he:=he₂.mp ((he₁ hy).mpr hm')
  change (inDeg f (w,m):ℝ)+D f m y≤1-(r:ℝ) at he
  rw [hd ((le_max_left _ _).trans_lt hm)] at he
  have hm₁:f (z,w,m)=true := Bool.le_iff_imp.mp (ha le_rfl le_rfl
    ((le_max_right _ _).trans hm.le)) h
  have hu:=inDeg_lower ha (hz.1.trans_le (lowerCut (flipOuter f)).2.2) hm₁
  have hl:(z:ℝ)<(r:ℝ)+(1-(plateauRank (flipOuter f):ℝ)):=hz.2
  linarith only [he,hu,hl]

omit d in
lemma mass_upper (a:I) : volume.real (Ioi a)=1-(a:ℝ) := by
  rw [measureReal_def,unitInterval.volume_Ioi,ENNReal.toReal_ofReal (sub_nonneg.mpr a.2.2)]

theorem extra_value (hg:(upperTrace (flipOuter f) x:ℝ)+(plateauRank f:ℝ)<1+(r:ℝ))
    (hy:y∈short f r) (hp:0<y) :
    ((upperTrace (flipOuter f) x:ℝ)-r)*volume.real (extras f r x) -
      (∫ z in extras f r x,D f y z) = gift f r x := by
  let S:=extras f r x
  let F:=fun z:I=>(upperTrace (flipOuter f) x:ℝ)-r-D f y z
  have he : MeasurableSet S := extras_meas d.fit.alt r x
  have hd : Integrable (fun z=>D f y z) volume :=
    ((D_bd d.fit.meas).comp (show Measurable (fun z:I=>(y,z)) by fun_prop)).int
  have hu:((upperTrace (flipOuter f) x:ℝ)-r)*volume.real (extras f r x) -
      (∫ z in extras f r x,D f y z) = ∫ z,S.indicator F z := by
    rw [integral_indicator he]
    unfold F S
    rw [integral_sub (integrable_const _) hd.integrableOn,setIntegral_const,smul_eq_mul,mul_comm]
  rw [hu,gift,←integral_indicator measurableSet_Iio]
  apply integral_congr_ae
  filter_upwards [extra_tail d] with z hz
  by_cases ht:z<lowerCut f
  · rw [indicator_of_mem (show z∈Iio (lowerCut f) from ht)]
    change _ = max ((upperTrace (flipOuter f) x:ℝ)-t f+((upperTrace f z:ℝ)-q f)-
      (1+(r:ℝ)-q f-t f)) 0
    by_cases h:1+(r:ℝ)<(upperTrace (flipOuter f) x:ℝ)+(upperTrace f z:ℝ)
    · rw [indicator_of_mem (show z∈S from ⟨ht,h⟩),max_eq_left (by linarith only [h])]
      unfold F
      rw [hz ht (show (plateauRank f:ℝ)<upperTrace f z by linarith only [hg,h]) y hy hp]
      ring
    rw [indicator_of_notMem (show z∉S from fun he=>h he.2),max_eq_right (by linarith only [h])]
  rw [indicator_of_notMem (show z∉S from fun he=>ht he.1),
    indicator_of_notMem (show z∉Iio (lowerCut f) from ht)]

#print axioms extra_tail
#print axioms extra_value

end Colouring.Continuum.Residual.Arms.Lift

