module

public import StrictHingeLevels

@[expose] public section


/-! W05. Both exterior implications transport saturated action sections to the complementary arms. -/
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

variable (d:Regime g h l)
lemma triple_mask {S T U:Set I} (hh:Measurable h)
    (hs:MeasurableSet S) (ht:MeasurableSet T) (hu:MeasurableSet U)
    (he:∀ᵐ v:Pair,v.1∈S→v.2∈T→∀ᵐ z:I,z∈U→h (v.1,v.2,z)=true) :
    ∀ᵐ v:Colouring.Continuum.T,v.1∈S → v.2.1∈T → v.2.2∈U → h v=true := by
  have mp : MeasurePreserving (fun v:Colouring.Continuum.T => ((v.1,v.2.1),v.2.2)) volume volume :=
    PairStep.outward_mp.symm
  have hh' : ∀ᵐ v:Pair×I,v.1.1∈S → v.1.2∈T → v.2∈U → h (v.1.1,v.1.2,v.2)=true := by
    have hm : MeasurableSet {v:Pair×I|v.1.1∈S → v.1.2∈T → v.2∈U → h (v.1.1,v.1.2,v.2)=true} := by
      simp only [imp_iff_not_or]
      exact (hs.preimage measurable_fst.fst).compl.union
        ((ht.preimage measurable_fst.snd).compl.union
          ((hu.preimage measurable_snd).compl.union ((event_meas hh).preimage
            (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))))
    rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae hm]
    filter_upwards [he] with v hv
    by_cases hw:v.1∈S ∧ v.2∈T
    · filter_upwards [hv hw.1 hw.2] with z hz _ _ h
      exact hz h
    exact Eventually.of_forall fun _ h h' => (hw ⟨h,h'⟩).elim
  exact mp.quasiMeasurePreserving.ae hh'

lemma initial_exists (hp:0<cRank g l) (hu:cRank g l≤Strip.L g l)
    {P:I→Prop} (hh:∀ᵐ i:I,P i) : ∃ i:I,i∈initial g l ∧ P i := by
  have hm : volume (initial g l)≠0 := by
    intro h
    have he := H_mass hp.le hu
    change volume.real (initial g l)=_ at he
    rw [measureReal_def,h,ENNReal.toReal_zero] at he
    exact hp.ne he
  exact Measure.exists_mem_of_measure_ne_zero_of_ae hm (ae_restrict_of_ae hh)

include a c d
theorem run_in :
    ∀ᵐ v:T,v.1∈initial g l → v.2.1∈J g l \ leftSet g l → v.2.2∈J g l ∪ Strip.band g →
      h v=true := by
  apply triple_mask c.blocks.meas (H_meas ..) (measurableSet_Ioo.diff (H_meas ..))
    (measurableSet_Ioo.union measurableSet_Ioo)
  filter_upwards [level_in a c d,ae_before d.phase.forward,ae_before c.blocks.residual]
    with v hv hw hh hx hy
  obtain ⟨i,hi,he,ht⟩ := initial_exists d.phase.pos d.phase.size (hw.and hh)
  apply he hi hx.1 hy.1
  rw [ht hi.1.2 hx.1.2 hy.1.2]
  exact cut_high (flipOuter_alt a.flat.alt) (x:=v.2) (y:=v.1) (hv hx hy) hi.1.2

theorem run_out :
    ∀ᵐ v:T,v.1∈J g l → v.2.1∈J g l \ rightSet g l → v.2.2∈initial g l → h v=true := by
  have hs : ∀ᵐ v:Pair,v.1∈J g l \ rightSet g l → v.2∈initial g l →
      ∀ᵐ z:I,z∈J g l → h (z,v)=true := by
    filter_upwards [level_out a c d,ae_after d.phase.backward,ae_after c.blocks.residual]
      with v hv hw hh hx hy
    obtain ⟨i,hi,he,ht⟩ := initial_exists d.phase.pos d.phase.size (hw.and hh)
    apply he hx.1 hy.1 hi
    rw [ht hx.1.2 hy.1.2 hi.1.2]
    exact cut_high a.flat.alt (hv hx hy) hi.1.2
  have hm : MeasurableSet {v:Pair×I|v.2∈J g l → v.1.1∈J g l \ rightSet g l →
      v.1.2∈initial g l → h (v.2,v.1)=true} := by
    simp only [imp_iff_not_or]
    exact (measurableSet_Ioo.preimage measurable_snd).compl.union
      (((measurableSet_Ioo.diff (H_meas ..)).preimage measurable_fst.fst).compl.union
        (((H_meas ..).preimage measurable_fst.snd).compl.union
          ((event_meas c.blocks.meas).preimage measurable_swap)))
  have mp : MeasurePreserving (Prod.swap:T→Pair×I) volume volume :=
    Measure.measurePreserving_swap
  apply mp.quasiMeasurePreserving.ae (p:=fun v => v.2∈J g l → v.1.1∈J g l \ rightSet g l →
    v.1.2∈initial g l → h (v.2,v.1)=true)
  rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae hm]
  filter_upwards [hs] with v hv
  by_cases hw:v.1∈J g l \ rightSet g l ∧ v.2∈initial g l
  · filter_upwards [hv hw.1 hw.2] with z hz h _ _
    exact hz h
  exact Eventually.of_forall fun _ _ h h' => (hw ⟨h,h'⟩).elim

#print axioms run_in
#print axioms run_out


end Colouring.Continuum.Residual.Arms
