module

public import TreeEulerColumn

@[expose] public section


/-! R10. A positive band section pays the incoming interface at the
actual parent price. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Mark
open ZPlateau Hessian Strip Large
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

lemma column_bd (g : Rule) (l : I) (hh : Measurable h) : Bounded (column g h l) := by
  let c := height g l+Large.gap g
  have hc : Bounded (fun v:Pair × I => (c-incoming g h l (v.2,v.1.1))*W h v.2 v.1.1 v.1.2) :=
    ((Bounded.const _).sub ((incoming_bd g l hh).comp
      (measurable_snd.prodMk measurable_fst.fst))).mul ((Collapse.bbits hh).comp measurable_swap)
  exact (slot_bd hc _ _).add (((Bounded.const _).mul
    ((Bounded.const _).sub (incoming_bd g l hh))).mul (outX_bd g hh))

lemma outX_bounds (g : Rule) (hh : Measurable h) (hg : Selected g) (v : Pair) :
    outX g h v ∈ Icc (0:ℝ) (Large.gap g) := by
  refine ⟨integral_nonneg (fun _ => (bits_bounds _ _).1),?_⟩
  have hm := setIntegral_mono_on (s:=Strip.band g)
    (show IntegrableOn (fun z => W h v.1 v.2 z) (Strip.band g) volume from
      ((Collapse.bbits hh).comp (measurable_const.prodMk
        (measurable_const.prodMk measurable_id))).int.integrableOn)
    (integrable_const 1) measurableSet_Ioo (fun _ _ => (bits_bounds _ _).2)
  rw [setIntegral_const,smul_eq_mul,band_mass hg,mul_one] at hm
  exact hm

lemma height_gap (g : Rule) (l : I) : height g l+Large.gap g=q g-l := by
  change 1-(l:ℝ)-(1-t g)+(q g-t g)=q g-l
  ring

include a b c
theorem positive_B :
    ∀ᵐ v : Pair, v.1∈Strip.J g l → v.2 ∈ Strip.band g → 0 < outX g h v →
      incoming g h l v ≤ height g l+Large.gap g := by
  have hu := (pins a b c).through
  filter_upwards [ae_after (weak_response c.blocks.meas c.blocks.opt),
    ae_after (measurePreserving_snd.quasiMeasurePreserving.ae hu),
    (strip_pairs a b c).2.2.2.1] with v hr hu hn hx hy hv
  by_contra! h'
  apply hv.ne'
  apply integral_eq_zero_of_ae
  rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hr,hu] with z hz hz' hz''
  apply W_zero
  intro hi
  have ht := hz.1 hi
  change N h v.1 v.2+D h v.2 z ≤ 1-0/2 at ht
  rw [hz' hy.1 hz'',hn hx hy] at ht
  rw [height_gap] at h'
  exact h'.not_ge (by
    change (∫ x in Strip.J g l, W h x v.1 v.2) ≤ _
    linarith only [ht,(outX_bounds g c.blocks.meas a.term.sel (v.2,z)).1])

theorem select_A :
    ∀ᵐ v : Pair, v.1∈Strip.J g l → v.2 ∈ Strip.band g → ∀ᵐ i, i ∈ Strip.J g l →
      h (i,v.1,v.2)=true →
      incoming g h l (i,v.1)+outX g h v ≤ height g l+Large.gap g := by
  have hh : ∀ᵐ t : T, t.1∈Strip.J g l → t.2.1 ∈ Strip.J g l →
      N h t.1 t.2.1=(l:ℝ)+incoming g h l (t.1,t.2.1) :=
    (show MeasurePreserving (fun v:T => (v.1,v.2.1)) volume volume from
      measurePreserving_fst.comp PairStep.outward_mp.symm).quasiMeasurePreserving.ae (interior a b c)
  filter_upwards [ae_before (weak_response c.blocks.meas c.blocks.opt),ae_before hh,
    (pins a b c).through] with v hr hn hd hx hy
  filter_upwards [hr,hn] with i hi hi' hv hh'
  have ht := hi.1 hh'
  change N h i v.1+D h v.1 v.2 ≤ 1-0/2 at ht
  rw [hi' hv hx,hd (a.term.sel.orient.trans_lt hx.1) hy] at ht
  rw [height_gap]
  linarith only [ht]

#print axioms positive_B
#print axioms select_A
end Colouring.Continuum.Residual.Mark
