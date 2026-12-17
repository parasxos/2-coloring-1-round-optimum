module

public import StrictEulerEdges

@[expose] public section


/-! R10. Two ordered comparisons at finite marked pairs in the residual. -/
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


open ResetData
def errIn (g h: Rule) (l i:I) := ∫ z in J g l,max (1-q g-rows g l-N h z i) 0
def errOut (g h: Rule) (l i:I) := ∫ z in J g l,max (1-q g-cols g l-D h i z) 0

lemma cap {A:Set I} (hm:MeasurableSet A) (g:Rule) (l:I) :
    volume.real (A \ J g l)=volume.real A-volume.real (A∩J g l) := by
  have he : A \ J g l = A \ (A∩J g l) := by ext;simp
  rw [he,measureReal_sdiff inter_subset_left (hm.inter measurableSet_Ioo)]

lemma obv (A B:ℝ) : A ≤ B + max (A-B) 0 := by linarith only [le_max_left (A-B) 0]

include a b c
theorem reverse :
    ∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l →
      (β g l-height g l-Large.gap g)*(Strip.L g l-outMiss g l v.1 v.2) ≤
      (Strip.L g l-outMiss g l v.1 v.2-height g l)*inMiss g l v.1 v.2+errOut g h l v.2 := by
  have hk := c.blocks.meas
  have hm := ResetData.response hk c.blocks.opt (fun _ => Ioi (lowerCut g))
    (fun p => outSet h p.1 p.2 \ J g l) (measurableSet_Ioi.preimage measurable_snd)
    (((event_meas hk).preimage (measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk measurable_snd))).diff (measurableSet_Ioo.preimage measurable_snd))
  filter_upwards [hm,pair_data a b c,measurePreserving_fst.quasiMeasurePreserving.ae
    (ae_rev (CrossStrip.income a c.blocks c.pure))] with v hv hh hn hx hy
  let d := hh hx hy
  have hu : volume.real (outSet h v.1 v.2 \ J g l)≤q g-height g l := by
    rw [cap (out_meas hk _ _),d.out_mass,Strip.L,height,show (edge g:ℝ)=1-t g from rfl,
      show volume.real (outSet h v.1 v.2)=D h v.1 v.2 from rfl]
    linarith only [d.out_upper]
  rw [← pay_orig hk] at hv
  have he := gain (inc_meas hk v.1 v.2) (out_meas hk v.1 v.2) (H:=J g l)
    measurableSet_Ioo (n_int hk v.1) (d_int hk v.2)
    (((integrable_const (1-q g-cols g l)).sub (d_int hk v.2)).sup (integrable_const 0))
    d.inc_small hu (hn.mono fun _ hz h => hz h) (C:=1-q g-cols g l)
    (ae_of_all _ fun z _ => obv _ _)
    (fun _ => le_max_right _ _) hv
  rw [show volume.real (inc h v.1 v.2)=N h v.1 v.2 from rfl,d.inc_eq,d.out_mass,
    show (lowerCut g:ℝ)=q g from rfl,
    show 1-q g-cols g l-q g=β g l-height g l-Large.gap g by
      rw [β,height_id];unfold u Large.gap;ring] at he
  rw [sub_sub_cancel] at he
  exact he

#print axioms reverse

theorem direct_actual :
    ∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l →
      (α g l-height g l)*(Strip.L g l-inMiss g l v.1 v.2) ≤
      (Strip.L g l-inMiss g l v.1 v.2-height g l)*
        (1-t g-D h v.1 v.2)+errIn g h l v.1 := by
  have hk := c.blocks.meas
  have hm := ResetData.response hk c.blocks.opt
    (fun p => inc h p.1 p.2 \ J g l) (fun _ => Ioi (small g))
    (((event_meas hk).preimage (measurable_snd.prodMk measurable_fst)).diff
      (measurableSet_Ioo.preimage measurable_snd)) (measurableSet_Ioi.preimage measurable_snd)
  filter_upwards [hm,pair_data a b c,measurePreserving_snd.quasiMeasurePreserving.ae
    (ae_fwd (c.blocks.out_flat a))] with v hv hh hn hx hy
  let d := hh hx hy
  have hu : volume.real (inc h v.1 v.2 \ J g l)≤(small g:ℝ)-height g l := by
    rw [cap (inc_meas hk _ _),d.inc_mass,Strip.L,height,show (edge g:ℝ)=1-t g from rfl,
      show (small g:ℝ)=t g from rfl,show volume.real (inc h v.1 v.2)=N h v.1 v.2 from rfl,d.inc_eq]
    linarith
  rw [← pay_orig hk] at hv
  have hw : worth (D h v.2) (fun z=>N h z v.1) (Ioi (small g)) (inc h v.1 v.2 \ J g l) ≤
      worth (D h v.2) (fun z=>N h z v.1) (outSet h v.1 v.2) (inc h v.1 v.2) := by
    unfold pay at hv
    unfold worth
    linarith only [hv]
  have he := gain (out_meas hk v.1 v.2) (inc_meas hk v.1 v.2) (H:=J g l)
    measurableSet_Ioo (d_int hk v.2) (n_int hk v.1)
    (((integrable_const (1-q g-rows g l)).sub (n_int hk v.1)).sup (integrable_const 0))
    d.out_small hu (hn.mono fun _ hz h => by rw [OneFlat.end_cut a b] at hz;exact hz h)
    (C:=1-q g-rows g l) (ae_of_all _ fun _ _ => obv _ _) (fun _ => le_max_right _ _) hw
  rw [show volume.real (outSet h v.1 v.2)=D h v.1 v.2 from rfl,d.inc_mass,
    show (small g:ℝ)=t g from rfl,
    show 1-q g-rows g l-t g=α g l-height g l by rw [α,height_id];unfold u;ring] at he
  exact he

theorem direct :
    ∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l →
      (α g l-height g l)*(Strip.L g l-inMiss g l v.1 v.2) ≤
      max (Strip.L g l-inMiss g l v.1 v.2-height g l) 0*
        (outMiss g l v.1 v.2+Large.gap g)+errIn g h l v.1 := by
  filter_upwards [direct_actual a b c,pair_data a b c] with v hv hh hx hy
  let d := hh hx hy
  refine (hv hx hy).trans (add_le_add_left ?_ _)
  exact mul_le_mul (le_max_left _ _) (by unfold Large.gap;linarith only [d.out_lower])
    (by linarith only [d.out_upper,show 0≤outMiss g l v.1 v.2 from
      integral_nonneg (fun _ => sub_nonneg.mpr (bits_bounds g _).2)]) (le_max_right _ _)

#print axioms direct_actual
#print axioms direct


end Colouring.Continuum.Residual.Arms
