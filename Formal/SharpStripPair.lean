module

public import SharpStripLimits
public import StrictResetCap

@[expose] public section


/-! A07. A lower bound for the incoming degree implies the
outgoing intermediate wing vanishes. The comparison applies
to the current optimizer, including any previous resets. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
open Collapse (Bounded bbits)

variable {f g h : Rule} {e X s m l : I} {p : Blocks}

lemma left_pair {P : T → Prop} (hp : ∀ᵐ z:T, P z) :
    ∀ᵐ q:Pair, ∀ᵐ z:I, P (q.1,q.2,z) := by
  have mp : MeasurePreserving (fun p : Pair × I => (p.1.1,p.1.2,p.2)) volume volume :=
    volume_preserving_prodAssoc
  have he := mp.quasiMeasurePreserving.ae hp
  rw [Measure.volume_eq_prod] at he
  exact Measure.ae_ae_of_ae_prod he

lemma right_pair {P : T → Prop} (hp : ∀ᵐ z:T, P z) :
    ∀ᵐ q:Pair, ∀ᵐ z:I, P (z,q.1,q.2) := by
  have mp : MeasurePreserving (Prod.swap : Pair × I → T) volume volume :=
    Measure.measurePreserving_swap
  have he := mp.quasiMeasurePreserving.ae hp
  rw [Measure.volume_eq_prod] at he
  exact Measure.ae_ae_of_ae_prod he

lemma weak_bit (hm : Measurable h) (ho : Optimal 0 h) :
    ∀ᵐ z:T, (h z = true → N h z.1 z.2.1 + D h z.2.1 z.2.2 ≤ 1) ∧
      (h z ≠ true → 1 ≤ N h z.1 z.2.1 + D h z.2.1 z.2.2) := by
  filter_upwards [weak_response hm ho] with z hz
  simp only [zero_div,sub_zero] at hz
  exact ⟨hz.1,fun e => hz.2 (Bool.eq_false_iff.mpr e)⟩

private lemma equal_bits {x y z : I} (he : h (x,y,z) = g (x,y,z)) :
    bits h (x,y,z) = bits g (x,y,z) := by
  by_cases hh : h (x,y,z)=true
  · exact (W_true hh).trans (W_true (he.symm.trans hh)).symm
  exact (W_false hh).trans (W_false (fun h => hh (he.trans h))).symm

namespace Prefix
variable (b : Prefix f g h l p) (a : Endpoint f g e X s m)
include b a

theorem incoming_floor :
    ∀ᵐ z:Pair, z.1 ∈ Ioo (lowerCut g) (σ l) → z.2 ∈ Ioo (lowerCut g) (σ l) →
      1-q g-inMiss g l z.1 z.2 ≤ N h z.1 z.2 := by
  filter_upwards [right_pair b.idle,right_pair b.cube] with z hz hc hy hx
  rw [show N h z.1 z.2 = ∫ w, bits h (w,z.1,z.2) from (Collapse.int_in b.meas z).symm]
  apply in_floor ((bbits b.meas).comp (measurable_id.prodMk measurable_const))
    ((bbits a.flat.meas).comp (measurable_id.prodMk measurable_const))
    (fun _ => (bits_bounds _ _).1) (hy.1.trans hy.2).le
  filter_upwards [hz,hc] with w hw hw'
  constructor
  · intro hm
    have he := hw (Or.inl fun he => he.2.2.elim hm.2.not_gt
      (fun he' => he'.elim hy.2.not_gt hx.2.not_gt))
    exact equal_bits he
  intro hm
  exact W_true (by_contra fun hh => hy.2.not_gt
    ((hw' (hy.1.trans (hy.2.trans hm)) hy.1 hx.1 (Or.inl hm)).mp hh).1)

theorem outgoing_bound :
    ∀ᵐ z:Pair, z.1 ∈ Ioo (lowerCut g) (σ l) → z.2 ∈ Ioo (lowerCut g) (σ l) →
      D h z.1 z.2 ≤ 1-t g-outMiss g l z.1 z.2 ∧
      (1-q g<(z.2:ℝ) → inMiss g l z.1 z.2 < 1-2*q g →
       D h z.1 z.2 ≤ 1-q g-outMiss g l z.1 z.2) := by
  have hm := b.high_cap a
  rw [Measure.volume_eq_prod] at hm
  have hvm : t g+vm f < q g := by
    rw [a.t_eq,a.q_eq]
    linarith only [(lt_min_iff.mp a.vm_cap).2,a.active.proj.less]
  filter_upwards [left_pair b.idle,left_pair (b.low_out a),left_pair (weak_bit b.meas b.opt),
    b.incoming_floor a,measurePreserving_snd.quasiMeasurePreserving.ae
      (Measure.ae_ae_of_ae_prod hm)] with z hz hl hw hn hu hy hx
  have he {v:I} (hv : v ≤ lowerCut g) (hr : ∀ᵐ w, w<v → h (z.1,z.2,w)≠true) :
      D h z.1 z.2 ≤ 1-(v:ℝ)-outMiss g l z.1 z.2 := by
    rw [show D h z.1 z.2 = ∫ w, bits h (z.1,z.2,w) from (Collapse.int_out b.meas z).symm]
    apply out_ceiling ((bbits b.meas).comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))) ((bbits a.flat.meas).comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))) (fun _ => (bits_bounds _ _).2) hv
    filter_upwards [hz,hr] with w hw' hr'
    constructor
    · intro hm
      have hh := hw' (Or.inl fun he => he.2.2.elim hy.2.not_gt
        (fun he' => he'.elim hx.2.not_gt hm.2.not_gt))
      exact equal_bits hh
    exact fun hh => W_false (hr' hh)
  have he₀ := hl.mono fun _ h' => h' (hvm.trans (show q g < (z.2:ℝ) from hx.1))
  refine ⟨he a.term.sel.orient he₀,fun hp hh => he le_rfl ?_⟩
  filter_upwards [he₀,hw,hu,volume.ae_ne (lowerCut (flipOuter g))] with w hw₀ hw' hu' hne hwg hh'
  rcases hne.lt_or_gt with h₁|h₁
  · exact hw₀ h₁ hh'
  have h₂ : N h z.1 z.2 + D h z.2 w ≤ 1 := hw'.1 hh'
  have h₃ : 1-q g ≤ D h z.2 w := hu' hp h₁ hwg
  linarith only [h₂,h₃,hn hy hx,hh]

#print axioms incoming_floor
#print axioms outgoing_bound
end Prefix
end Colouring.Continuum.Strip
