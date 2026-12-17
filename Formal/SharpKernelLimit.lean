module

public import SharpKernelBand

@[expose] public section


/-! P16 and A05. Strict estimates at the two left limits and the
actual set of columns where the reverse activity could occur. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open ZPlateau Hessian
variable {f g : Rule} {e X s m : I}

def vm (f : Rule) : ℝ := sSup (V f '' Iio (lowerCut (flipOuter f)))
def rm (f : Rule) : ℝ := sSup (V (flipOuter f) '' Iio (lowerCut (flipOuter f)))
def spikes (f : Rule) : Set I :=
  {y | y < lowerCut f ∧ u f-vm f < V (flipOuter f) y}
def spikeLength (f : Rule) : ℝ := volume.real (spikes f)

lemma V_upper (f : Rule) {x : I} (hx : x < lowerCut (flipOuter f)) : V f x ≤ vm f :=
  le_csSup (show BddAbove (V f '' Iio (lowerCut (flipOuter f))) from
    ⟨1,by
      rintro _ ⟨y,_,rfl⟩
      exact (sub_le_self _ (lowerCut (flipOuter f)).2.1).trans (upperTrace (flipOuter f) y).2.2⟩)
    (mem_image_of_mem _ hx)

lemma R_upper (f : Rule) {x : I} (hx : x < lowerCut (flipOuter f)) :
    V (flipOuter f) x ≤ rm f :=
  le_csSup (show BddAbove (V (flipOuter f) '' Iio (lowerCut (flipOuter f))) from
    ⟨1,by
      rintro _ ⟨y,_,rfl⟩
      exact (sub_le_self _ (lowerCut f).2.1).trans (upperTrace f y).2.2⟩)
    (mem_image_of_mem _ hx)

lemma low_nonempty (h : Selected f) : (Iio (lowerCut (flipOuter f))).Nonempty :=
  ⟨0,tpos h⟩

lemma vm_nonneg (h : Selected f) : 0 ≤ vm f := by
  obtain ⟨y,hy,hy'⟩ := exists_between (show (0:I)<lowerCut (flipOuter f) from tpos h)
  exact (V_pos _ hy).trans (V_upper _ hy')

lemma rm_nonneg (h : Selected f) : 0 ≤ rm f := by
  obtain ⟨y,hy,hy'⟩ := exists_between (show (0:I)<lowerCut (flipOuter f) from tpos h)
  exact (V_pos _ hy).trans (R_upper _ hy')

lemma spikes_meas (ha : Alternating f) : MeasurableSet (spikes f) :=
  measurableSet_Iio.inter (measurableSet_lt measurable_const (V_bd (flipOuter_alt ha)).meas)

lemma spikeLength_nonneg (f : Rule) : 0 ≤ spikeLength f := measureReal_nonneg

namespace Endpoint
variable (a : Endpoint f g e X s m)
include a

lemma cost_nonneg : 0 ≤ hessianCost f := by
  have hw : Collapse.Bounded (endWeight s) :=
    (Collapse.Bounded.one.indicator (measurableSet_Iio (a:=s))).add
      (Collapse.Bounded.one.indicator (measurableSet_Ioi (a:=σ s)))
  have he := a.term.sel.best.quadratic_nonpos (event_meas a.term.sel.meas) (dir hw)
  rw [a.quad] at he
  exact sub_nonneg.mpr (sub_nonpos.mp
    (nonpos_of_mul_nonpos_right he (sq_pos_of_pos (show (0:ℝ)<s from a.init.pos))))

theorem left_limits : rm f + vm f < min 0.008 ((q f-t f)/2) := by
  have hh := a.budget measureReal_nonneg a.charged_gap a.charged_length
  refine lt_of_le_of_lt ?_ (hh.upper a.cost_nonneg)
  rw [← le_sub_iff_add_le]
  apply csSup_le ((low_nonempty a.active.sel).image _)
  rintro _ ⟨x,hx,rfl⟩
  rw [le_sub_iff_add_le,← le_sub_iff_add_le']
  apply csSup_le ((low_nonempty a.active.sel).image _)
  rintro _ ⟨y,hy,rfl⟩
  rw [le_sub_iff_add_le']
  obtain ⟨r,v,hr,hv,hr',hv',he⟩ := a.band_discriminant hx hy
  exact (add_le_add hr' hv').trans (hh.upper_sum hr hv a.cost_nonneg he).1

lemma vm_cap : vm f < min 0.008 ((q f-t f)/2) :=
  lt_of_le_of_lt (le_add_of_nonneg_left (rm_nonneg a.active.sel)) a.left_limits

lemma spike_after {y : I} (hy : y ∈ spikes f) : lowerCut (flipOuter f) ≤ y := by
  by_contra! h
  linarith only [hy.2,R_upper f h,(lt_min_iff.mp a.left_limits).1,a.active.sel.cuts.2.2.1]

theorem spike_gap : spikeLength f ≤ q f-t f := by
  have he : spikes f ≤ᵐ[volume] Ioo (lowerCut (flipOuter f)) (lowerCut f) := by
    filter_upwards [volume.ae_ne (lowerCut (flipOuter f))] with y hn hy
    exact ⟨lt_of_le_of_ne (a.spike_after hy) hn.symm,hy.1⟩
  exact (len_ae he).trans_eq (massIoo a.active.sel.orient)

theorem spike_area : spikeLength f*(u f-0.008) ≤ area f := by
  have hm := spikes_meas a.common.alt
  have he : (∫ y in Iio (lowerCut f), (spikes f).indicator (fun _ => u f-0.008) y) ≤ area f := by
    refine setIntegral_mono_on_ae ((integrable_const _).indicator hm).integrableOn
      (width_int a.common.meas a.common.alt).integrableOn measurableSet_Iio ?_
    filter_upwards [width_trace a.common.meas a.common.alt a.common.opt,
      width_range a.common.meas a.common.alt a.common.opt] with y hy hw hl
    by_cases h : y ∈ spikes f
    · rw [indicator_of_mem h,hy hl]
      exact (sub_le_sub_left (lt_min_iff.mp a.vm_cap).1.le _).trans h.2.le
    rw [indicator_of_notMem h]
    exact (hw hl).1
  have hs : spikes f ⊆ Iio (lowerCut f) := fun _ h => h.1
  rw [setIntegral_indicator hm,inter_eq_self_of_subset_right hs,setIntegral_const,smul_eq_mul] at he
  exact he

theorem spike_small : spikeLength f < 0.02 := by
  have hh := (div_le_iff₀ (upos a.active.sel)).mp a.area_cap
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ u f-0.008 by linarith only [a.active.sel.cuts.2.2.1])
  linarith only [a.spike_area,hh,mul_lt_mul_of_pos_right a.scalar.2.2.2.1 (upos a.active.sel),
    a.active.sel.cuts.2.2.1]

theorem spike_mark : spikeLength f ≤ 1.246*(area f/u f) := by
  rw [← mul_div_assoc,le_div_iff₀ (upos a.active.sel)]
  have he : u f ≤ 1.246*(u f-0.008) := by linarith only [a.active.sel.cuts.2.2.1]
  linarith only [a.spike_area,mul_le_mul_of_nonneg_left he (spikeLength_nonneg f)]

lemma spike_integrand {x y : I} (hx : 0 < x) (ht : x<lowerCut (flipOuter f))
    (hy : y<lowerCut f) :
    max ((upperTrace (flipOuter f) x:ℝ)+(upperTrace f y:ℝ)-1) 0 ≤
      (spikes f).indicator (fun _ => V f x) y := by
  by_cases hh : y ∈ spikes f
  · rw [indicator_of_mem hh]
    refine max_le ?_ (V_pos _ hx)
    unfold V
    linarith only [a.active.proj.caps.1 y hy]
  rw [indicator_of_notMem hh]
  apply max_le _ le_rfl
  have h₀ : (upperTrace f y:ℝ)-q f ≤ u f-vm f :=
    le_of_not_gt fun h' => hh ⟨hy,h'⟩
  have h₁ := V_upper f ht
  unfold V at h₁
  unfold u at h₀
  linarith only [h₀,h₁]

theorem spike_row : ∀ᵐ x, x<lowerCut (flipOuter g) → rowCost g x ≤ spikeLength f*V g x := by
  have hm := spikes_meas a.common.alt
  filter_upwards [a.dual,volume.ae_ne (0:I)] with x hx hn hl
  have he : rowCost g x ≤ ∫ z in Iio (lowerCut g), (spikes f).indicator (fun _ => V f x) z := by
    have hi := ((cost_bounded a.flat.alt).comp (measurable_const (a:=x) |>.prodMk measurable_id)).int
    refine setIntegral_mono_on_ae hi.integrableOn
      ((integrable_const _).indicator hm).integrableOn measurableSet_Iio ?_
    filter_upwards [a.trace] with z hz hy
    rw [a.left] at hy
    rw [a.right] at hl
    rw [hx,hz]
    exact a.spike_integrand (lt_of_le_of_ne x.2.1 hn.symm) hl hy
  have hs : spikes f ⊆ Iio (lowerCut f) := fun _ h => h.1
  rw [a.left,setIntegral_indicator hm,inter_eq_self_of_subset_right hs,setIntegral_const,smul_eq_mul] at he
  rw [V,hx,a.t_eq]
  exact he

theorem vm_bound :
    vm f ≤ 4*hessianCost f*spikeLength f/(q f-bCut f-spikeLength f)^2 := by
  apply csSup_le ((low_nonempty a.active.sel).image _)
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨r,v,hr,hv,_,hv',he⟩ := a.interval (mixed_general a) a.spike_row a.row_zero hy hy
  rw [a.pin,sub_self,mul_zero,sub_zero,sub_zero,zero_mul,add_zero] at he
  have hh := a.budget (spikeLength_nonneg f) a.spike_gap a.spike_mark
  exact hv'.trans (hh.upper_sum hr hv a.cost_nonneg he).2

#print axioms left_limits
#print axioms vm_bound
end Endpoint
end Colouring.Continuum
