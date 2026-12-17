module

public import TreeDialKeep

@[expose] public section

open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Dial
open ZPlateau Strip Hessian PairStep ResetData
open Residual.Arms (at_first)
open Collapse (Bounded bbits)
variable {h k:Rule} {w:I→ℝ}
variable {E B C J₀ A Y Z:Set I} {s:I}

namespace Setup
variable (d:Setup h E B C A J₀)
include d


omit d in
def left (h:Rule) (s:I) : Rule := fun v=>h (v.1,s,v.2.2)
omit d in
def right (h:Rule) (s:I) : Rule := fun v=>h (s,v.2)

lemma left_meas (s:I) : Measurable (left h s) :=
  d.meas.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd.snd))

lemma right_meas (s:I) : Measurable (right h s) :=
  d.meas.comp (measurable_const.prodMk measurable_snd)

lemma copy_value (s:I) (v:Pair) :
    PairStep.gain 0 h (left h s) (right h s) v =
    pay h v.1 v.2 (inc h s v.2) (outSet h s v.2)-K h v.1 v.2 := by
  rw [←gain_eq d.meas (inc_meas d.meas ..) (out_meas d.meas ..) v]
  have hi (x:I) : trial PairStep.inward (fun _=>inc h s v.2) (x,v)=left h s (x,v) := by
    change (if x∈inc h s v.2 then true else false)=h (x,s,v.2)
    cases e:h (x,s,v.2) <;>simp [inc,e]
  have ho (x:I) : trial outward (fun _=>outSet h s v.2) (v.1,v.2,x)=right h s (v.1,v.2,x) := by
    change (if x∈outSet h s v.2 then true else false)=h (s,v.2,x)
    cases e:h (s,v.2,x) <;>simp [outSet,e]
  simp only [PairStep.gain,PairStep.row,linear,diff,show ∀ x:I,PairStep.inward (v,x)=(x,v) from
    fun _ => rfl,show ∀ x:I,outward (v,x)=(v.1,v.2,x) from fun _=>rfl,hi,ho]

lemma transfer {i j:I} (hi:∀ᵐ z,z∈B → N h z i=N h z s)
    (hz:∀ᵐ z,h (z,s,j)≠h (z,i,j) → z∈B) :
    PairStep.gain 0 h (left h s) (right h s) (i,j) =
    K h s j-pay h s j (inc h i j) (outSet h i j) := by
  let G := fun x z => N h z x
  have he : (∫ z in inc h s j,G s z)-(∫ z in inc h i j,G s z)=
      (∫ z in inc h s j,G i z)-(∫ z in inc h i j,G i z) := by
    have hu := inc_meas d.meas s j
    have hv := inc_meas d.meas i j
    rw [←integral_indicator hu,←integral_indicator hv,←integral_indicator hu,←integral_indicator hv,
      ←integral_sub ((n_int d.meas s).indicator hu) ((n_int d.meas s).indicator hv),
      ←integral_sub ((n_int d.meas i).indicator hu) ((n_int d.meas i).indicator hv)]
    apply integral_congr_ae
    filter_upwards [hi,hz] with z hh hp
    by_cases h₀:h (z,s,j)=h (z,i,j)
    · cases he:h (z,i,j) <;>simp [inc,indicator,h₀,he]
    simp [indicator,hh (hp h₀)]
  rw [d.copy_value,←pay_orig d.meas,←pay_orig d.meas]
  unfold pay
  unfold G at he
  dsimp only
  linarith only [he]

lemma ordered :
    ∀ᵐ s:I,s∈E → ∀ᵐ v:Pair,s<v.1 → v.1∈E → v.2∈E →
      0 ≤ PairStep.gain 0 h (left h s) (right h s) v := by
  obtain ⟨ϕ,hϕ⟩ := d.price
  have reverse : ∀ᵐ v:T,pay h v.1 v.2.2 (inc h v.2.1 v.2.2) (outSet h v.2.1 v.2.2) ≤ K h v.1 v.2.2 := by
    have hm : MeasurableSet {v:T|pay h v.1 v.2.2 (inc h v.2.1 v.2.2)
        (outSet h v.2.1 v.2.2) ≤ K h v.1 v.2.2} := by
      have hh : Measurable (fun v:T => PairStep.gain 0 h (left h v.2.1) (right h v.2.1)
          (v.1,v.2.2)) := by
        unfold PairStep.gain PairStep.row linear diff left right
        have hp := meas_incident d.meas
        have ht := measurable_of_finite bit
        have hf := d.meas
        change T→Bool at h
        have hi := PairStep.inward.measurable
        have ho := PairStep.outward.measurable
        have bm {b:T→I→ℝ} (hb:Measurable (Function.uncurry b)) :
            Measurable (fun x:T => ∫ z,b x z) :=
          hb.stronglyMeasurable.integral_prod_right.measurable
        refine Measurable.sub (Measurable.add (bm ?_) (bm ?_)) (Measurable.mul (bm ?_) (bm ?_))
        all_goals unfold Function.uncurry;fun_prop
      convert measurableSet_le hh (measurable_const (a:=(0:ℝ))) using 1
      ext v
      change _ ↔ PairStep.gain 0 h (left h v.2.1) (right h v.2.1) (v.1,v.2.2) ≤ 0
      rw [d.copy_value,sub_nonpos]
      rfl
    have swap : MeasurePreserving (fun v:T=>(v.2.1,v.1,v.2.2)) volume volume :=
      outward_mp.comp ((Measure.measurePreserving_swap.prod (MeasurePreserving.id volume)).comp outward_mp.symm)
    have he := hm.preimage swap.measurable
    have ht : ∀ᵐ v:T, (v.2.1,v.1,v.2.2)∈{u:T|pay h u.1 u.2.2 (inc h u.2.1 u.2.2)
        (outSet h u.2.1 u.2.2) ≤ K h u.1 u.2.2} := by
      rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae he]
      filter_upwards with i
      exact response d.meas d.opt (fun p=>inc h i p.2) (fun p=>outSet h i p.2)
        ((event_meas d.meas).preimage (measurable_snd.prodMk
          (measurable_const.prodMk measurable_fst.snd)))
        ((event_meas d.meas).preimage (measurable_const.prodMk
          (measurable_fst.snd.prodMk measurable_snd)))
    exact swap.quasiMeasurePreserving.ae ht
  rw [Measure.volume_eq_prod] at reverse
  filter_upwards [Measure.ae_ae_of_ae_prod reverse,d.rev,ae_rev hϕ] with s hs hw hp h
  filter_upwards [hs,ae_before (hw h),measurePreserving_fst.quasiMeasurePreserving.ae (ae_rev hϕ)]
    with v he hh hu ht hy hz
  rw [d.transfer (s:=s)
    (by filter_upwards [hp,hu] with z hc hd hb;exact (hd hb hy).trans (hc hb h).symm)
    (hh.mono fun _ hw => (hw ht hy hz).2)]
  exact sub_nonneg.mpr he

#print axioms ordered
end Setup
end Colouring.Continuum.Dial
