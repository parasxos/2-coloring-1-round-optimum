module

public import TreeWeightedPlateau
public import TreeWeightedPremium
public import StrictPlateauLayer
public import SharpProjectionTail

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Strip
variable {f : Rule} {r : I}


private lemma early_zero (hf:Measurable f) (ha:Alternating f) (hs:OneAtTies (1-(r:ℝ)) f) :
    ∀ᵐ v:Pair,(v.2:ℝ)<plateauCut f → (outDeg f v:ℝ)=0 → 1-(r:ℝ)≤ (inDeg f v:ℝ) := by
  filter_upwards [ae_after (show ∀ᵐ v:T,_ from hs)] with v hv hx hd
  have he : ∀ᵐ z:I, f (v.1,v.2,z)=false := mass_zero_ae hd
  obtain ⟨t,hp,ht,hr⟩ := Action.sample_high (hv.and he)
  have he : ∀ n, 1-(r:ℝ) ≤ (inDeg f v:ℝ)+outDeg f (v.2,t n) := by
    intro n
    exact le_of_not_gt (fun e => Bool.false_ne_true ((hr n).2.symm.trans ((hr n).1.mpr e.le)))
  have ht' := tendsto_const_nhds (x:=(inDeg f v:ℝ)) |>.add
    (noPlateau_limit hf ha hp ht (plateau_before_cut ha hx))
  simpa only [add_zero] using ge_of_tendsto ht' (Eventually.of_forall he)

theorem trace_floor (hf:Measurable f) (ha:Alternating f) (hs:OneAtTies (1-(r:ℝ)) f)
    (hj:Stem f r) : ∀ᵐ x:I,lowerCut f<x → plateauCut f≤(upperTrace f x:ℝ) := by
  filter_upwards [ae_fwd (early_zero hf ha hs)] with x he hx
  obtain ⟨y,hy,hu⟩ := hj x hx
  by_contra! h
  obtain ⟨z,hz,hz',hh,hn⟩ := regular_between (upperTrace f x).2.1 h (plateauCut_box f).2
    (he.and (volume.ae_ne (1:I)))
  have hl := hh hz' (after_zero_above ha (show upperTrace f x<z from hz) 0)
  have hh : {b|f (b,x,z)=true} ⊆ Ioi y := by
    intro b hb
    by_contra! hn'
    have hw : f (y,x,z)=true := Bool.le_iff_imp.mp (ha (le_of_not_gt hn') le_rfl le_rfl) hb
    exact hu.not_ge ((threshold_of_bit ha hw).trans
      (threshold_le_upperTrace f y (lt_of_le_of_ne z.2.2 hn)))
  have hr : (inDeg f (x,z):ℝ) ≤ 1-(y:ℝ) :=
    (measureReal_mono hh).trans_eq (ResetData.length y)
  linarith only [hl,hr,show (r:ℝ)<y from hy]

theorem inverse_before (hf:Measurable f) (ha:Alternating f) (hs:OneAtTies (1-(r:ℝ)) f)
    (hj:Stem f r) {z:I} (hz:(z:ℝ)<plateauCut f) : inverseTrace f z≤q f := by
  by_contra! h
  obtain ⟨x,hx,hx',he⟩ := regular_between (lowerCut f).2.1 h measureReal_le_one (trace_floor hf ha hs hj)
  exact hz.not_ge ((he hx).trans (show (upperTrace f x:ℝ)≤z from le_of_lt_inverseTrace ha hx'))

private lemma high_bound (ha:Alternating f) {x i y z:I}
    (hi:i<1) (hr:upperTrace f x=1)
    (hp:∀ᵐ u:I,f (x,i,u)=true ↔ incident f (x,i,u) ≤ 1-(r:ℝ))
    (hy:y<1) (hz:z ≤ i) (hme:threshold f (z,y)=1) :
    (inDeg f (x,i):ℝ) ≤ (y:ℝ)-r := by
  have h₀ : volume {l | f (x,i,l) = true} ≠ 0 := by
    intro he
    have h₁ : (outDeg f (x,i):ℝ) = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr he
    exact hi.not_ge (hr.symm.trans_le (le_of_outDeg_zero ha h₁))
  obtain ⟨l,hl,hp',hn⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h₀
    (ae_restrict_of_ae (hp.and (volume.ae_ne (1:I))))
  have hu : threshold f (i,y) = 1 := le_antisymm (threshold f (i,y)).2.2
    (hme.symm.trans_le (threshold_mono ha (show (z,y) ≤ (i,y) from ⟨hz,le_rfl⟩)))
  have hb : f (i,l,y) = true := bit_of_lt ha ((lt_of_le_of_ne (show l ≤ (1:I) from l.2.2) hn).trans_eq hu.symm)
  have hh : (inDeg f (x,i):ℝ)+outDeg f (i,l)≤1-(r:ℝ) := hp'.mp hl
  linarith only [outDeg_lower ha hy hb,hh]

theorem inv_outer (hf:Measurable f) (ha:Alternating f) (hs:OneAtTies (1-(r:ℝ)) f)
    (hn:volume {p|threshold f p=1}≠0) :
    ∀ᵐ x:I,upperTrace f x=1 → (r:ℝ)+plateauLength (flipOuter f) ≤ inverseTrace f x := by
  have he := ae_after (show ∀ᵐ v:T,_ from hs)
  filter_upwards [ae_fwd he,in_high_limit hf ha] with x hx hh hr
  unfold plateauLength
  by_contra! h'
  have hu : plateauCut (flipOuter f)<1+(r:ℝ)-inverseTrace f x := by linarith only [h']
  have hm := plateau_ne_one (flipOuter_alt ha) (flip_plateau_pos hn)
  obtain ⟨y,hy,hy',_⟩ := regular_between (plateauCut_box _).1 (lt_min hm hu)
    (min_le_left _ _) (Eventually.of_forall (fun _ => trivial))
  obtain ⟨z,hz,hm⟩ := plateau_after_cut (flipOuter_alt ha) (x:=y) hy
  obtain ⟨t,hp,ht,hu⟩ := Action.sample_high hx
  have hs : 1 - inverseTrace f x ≤ (y:ℝ)-r := by
    apply le_of_tendsto (hh t hp ht)
    filter_upwards [ht.eventually (lt_mem_nhds hz)] with n hn
    exact high_bound ha (hp n) hr (hu n) (lt_min_iff.mp hy').1 hn.le hm
  linarith only [hs,(lt_min_iff.mp hy').2]

theorem projection_equal (hf:Measurable f) (ha:Alternating f) (hs:OneAtTies (1-(r:ℝ)) f)
    (hj:Stem f r) (hn:volume {p|threshold f p=1}≠0)
    (he:q f-(r:ℝ)<plateauLength (flipOuter f)) : upperCut f=plateauCut f := by
  refine le_antisymm (upper_le_plateau f) (le_of_not_gt fun h => ?_)
  obtain ⟨x,hx,hx',hi⟩ := regular_between (upperCut_box f).1 h (plateauCut_box _).2
    (inv_outer hf ha hs hn)
  linarith only [hi (upper_after_cut ha hx),inverse_before hf ha hs hj hx',he]

#print axioms trace_floor
#print axioms inverse_before
#print axioms inv_outer
#print axioms projection_equal
end Colouring.Continuum.WeightedLayer
