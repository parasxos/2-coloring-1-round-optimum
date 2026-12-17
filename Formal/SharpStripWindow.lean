module

public import SharpStripScalar
public import SharpSpikeFinal
public import StripPrefix
public import TreeSpikeFinal
public import TreeEndFinal

@[expose] public section


/-! A08. Recover the endpoint bound with the actual first strip and
bound the prefix length before passing to any limiting shell. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian

variable {f g h : Rule} {e X s m l : I} {p : Blocks}

private lemma choose {x y : I} {P : I → Prop} (h : x<y) (hp : ∀ᵐ i, P i) :
    ∃ i ∈ Ioo x y, P i := by
  have he : volume (Ioo x y) ≠ 0 := by
    rw [unitInterval.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne'
  exact Measure.exists_mem_of_measure_ne_zero_of_ae he (ae_restrict_of_ae hp)

theorem Uniform.length {b : ℝ} (q : Uniform p l b) (hb : 0 < b) :
    (l:ℝ)=b ∨ 2*b ≤ (l:ℝ) := by
  obtain ⟨v,hv,hl⟩ := q.last
  by_cases hu : v=1
  · rw [hu,show ((1:I):ℝ)=1 from rfl] at hv
    exact Or.inl (by linarith)
  have he : σ l < v := show 1-(l:ℝ) < (v:ℝ) from by linarith only [hv,hb]
  obtain ⟨i,hi,hi',hj⟩ := choose (lt_of_le_of_ne (show v ≤ 1 from v.2.2) hu) (q.interior.and q.same)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hi' (he.trans hi.1)
  have h₅ : v ≤ p.lo i := by
    by_contra! h'
    obtain ⟨j,hj',hu,hv'⟩ := choose h' (hl.and (hj (he.trans hi.1)))
    have hh := (hu (h₁.trans_lt hj'.1) hj'.2).2.symm.trans
      (hv' hj'.1 (hj'.2.trans (hi.1.trans h₃))).2
    exact (hi.1.trans h₃).ne hh
  right
  linarith only [hv,h₄,show (v:ℝ)≤p.lo i from h₅,(p.hi i).2.2]

variable (a : Endpoint f g e X s m)
include a

theorem mass_test : 1 ≤ (t f+bCut f)*(3-4*bCut f+2*(bCut f)^2) := by
  have hs : bRank f ≤ σ m := by rw [a.top]; exact le_rfl
  obtain ⟨_,q⟩ := a.active.simultaneous a.common.pos hs a.common.flat a.common.flat'
  exact q.bound

theorem window (b : Prefix f g h l p) (hB : 0 < area (flipOuter f))
    (hl : (l:ℝ) < 0.303*t f) :
    Frame (t f-l) (u f) (q f-t f) (rm f) (vm f) := by
  have d := a.active.proj.budgets a.active.sel
  obtain ⟨ht,ha⟩ := mass_window d.tp d.bpo (mass_test a) (a.spike_short hB) hl
    (b.blocks.length d.bpo)
  exact ⟨ha,by linarith only [d.order,d.high,l.2.1],d.room,by linarith only [d.low,d.sum],
    sub_pos.mpr d.order,by linarith only [d.high,ht],rm_nonneg a.active.sel,
    vm_nonneg a.active.sel,(lt_min_iff.mp a.left_limits).1,(lt_min_iff.mp a.vm_cap).2⟩

theorem suffix_area (hl : l ≤ firstLow f) :
    area (flipOuter f) = ∫ x in Ioo l (lowerCut (flipOuter f)), V f x := by
  have c := a.firstLow_flat.flip
  rw [area,initial_split (width_int c.meas c.alt) (hl.trans c.leL)]
  have he := width_trace c.meas c.alt c.opt
  have hz : (∫ x in Iio l, width (flipOuter f) x)=0 := by
    apply integral_eq_zero_of_ae
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Iio]
    filter_upwards [he,c.flat] with x hx hx' hxl
    rw [hx (lt_of_lt_of_le hxl (hl.trans c.leL)),hx' (lt_of_lt_of_le hxl hl),q,sub_self];rfl
  rw [hz,zero_add]
  exact setIntegral_congr_ae measurableSet_Ioo (he.mono fun _ hx h' => hx h'.2)

theorem suffix_budget {k : ℝ} (hk : Sharp.BinaryMinimum gamma k) (hd : 0.003 < q f-t f)
    (hl : l ≤ firstLow f) (hs : (l:ℝ) < 0.303*t f) :
    (1-q f-l)*(area (flipOuter f)/(t f-l))+(q f-t f)*vm f <
      u f*(q f-t f)+area (flipOuter f)-area f := by
  have d := a.active.proj.budgets a.active.sel
  have hp : (l:ℝ) < t f := by linarith only [hs,d.tp]
  have he : area (flipOuter f) ≤ (t f-l)*vm f := by
    have hh : (∫ x in Ioo l (lowerCut (flipOuter f)), V f x) ≤
        ∫ _ in Ioo l (lowerCut (flipOuter f)), vm f :=
      setIntegral_mono_on (V_bd a.common.alt).int.integrableOn (integrable_const _) measurableSet_Ioo
        (fun _ hx => V_upper f hx.2)
    rw [← suffix_area a hl,setIntegral_const,smul_eq_mul,massIoo hp.le] at hh
    exact hh
  exact a.spike_decision hk hd l.2.1 (by linarith only [hs,d.tp])
    (div_nonneg d.Bp (sub_nonneg.mpr hp.le)) ((div_le_iff₀ (sub_pos.mpr hp)).mpr
      (he.trans_eq (mul_comm _ _))) (mul_div_cancel₀ _ (sub_pos.mpr hp).ne').le

#print axioms window
#print axioms suffix_budget
end Colouring.Continuum.Strip
