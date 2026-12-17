module

public import SharpStripData

@[expose] public section


/-! A07. Exact one-sided traces of the three positions. Monotonicity
forces a nonzero exterior trace onto a full central column or row. -/

open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau
open Collapse (Bounded)

variable {g : Rule} {l x y z i : I}

lemma incoming_bd (hg : Measurable g) (l : I) : Bounded (incomingTrace g l) :=
  Bounded.one.indicator (measurableSet_le (inDeg_meas hg) measurable_const)

lemma central_bd (hg : Measurable g) (l : I) : Bounded (centralTrace g l) :=
  Bounded.one.indicator (measurableSet_lt (threshold_meas hg) measurable_const)

lemma outgoing_bd (hg : Measurable g) (l : I) : Bounded (outgoingTrace g l) :=
  Bounded.one.indicator (measurableSet_le (outDeg_meas hg) measurable_const)

lemma ind_box {X : Type} (S : Set X) (x : X) : S.indicator (1:X→ℝ) x ∈ Icc (0:ℝ) 1 := by
  by_cases hx : x ∈ S <;> simp [hx]

lemma cut_high (ha : Alternating g) (h : outDeg g (x,y) ≤ l) (hz : z < σ l) :
    g (x,y,z) ≠ true := by
  intro hi
  have he := outDeg_lower ha (hz.trans_le (σ l).2.2) hi
  linarith only [he,show (outDeg g (x,y):ℝ) ≤ l from h,show (z:ℝ)<1-(l:ℝ) from hz]

lemma cut_low (h : l < outDeg g (x,y)) : ∃ z, z < σ l ∧ g (x,y,z)=true := by
  by_contra! hh
  have hs : {z | g (x,y,z) = true} ⊆ Ici (σ l) :=
    fun z hz => le_of_not_gt fun h' => hh z h' hz
  have he := measureReal_mono (μ:=volume) hs
  rw [measureReal_def volume (Ici _),unitInterval.volume_Ici,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (σ l).2.2),unitInterval.coe_symm_eq,sub_sub_cancel] at he
  exact h.not_ge he

lemma incident_limit (ha : Alternating g) {v : ℕ → I} (hv : ∀ n, v n < σ l)
    (ht : Tendsto v atTop (𝓝 (σ l))) (x y : I) :
    ∀ᶠ n in atTop, bits g (x,y,v n) = 1-outgoingTrace g l (x,y) := by
  rcases le_or_gt (outDeg g (x,y)) l with hh|hh
  · rw [outgoingTrace,indicator_of_mem (show (x,y)∈{p | outDeg g p ≤ l} from hh),Pi.one_apply,sub_self]
    exact Eventually.of_forall fun n => Hessian.W_false (cut_high ha hh (hv n))
  rw [outgoingTrace,indicator_of_notMem (show (x,y)∉{p | outDeg g p ≤ l} from hh.not_ge),sub_zero]
  obtain ⟨z,hz,hz'⟩ := cut_low hh
  filter_upwards [ht.eventually (lt_mem_nhds hz)] with n hn
  exact Hessian.W_true (Bool.le_iff_imp.mp (ha le_rfl le_rfl hn.le) hz')

lemma prior_limit (ha : Alternating g) {v : ℕ → I} (hv : ∀ n, v n < σ l)
    (ht : Tendsto v atTop (𝓝 (σ l))) (x y : I) :
    ∀ᶠ n in atTop, bits g (v n,x,y) = 1-incomingTrace g l (x,y) :=
  incident_limit (flipOuter_alt ha) hv ht y x

lemma middle_limit (ha : Alternating g) {v : ℕ → I} (hv : ∀ n, v n < σ l)
    (ht : Tendsto v atTop (𝓝 (σ l))) (x y : I) :
    ∀ᶠ n in atTop, bits g (x,v n,y) = 1-centralTrace g l (x,y) := by
  rcases lt_or_ge (threshold g (x,y)) (σ l) with hh|hh
  · rw [centralTrace,indicator_of_mem (show (x,y)∈{p | threshold g p < σ l} from hh),Pi.one_apply,sub_self]
    filter_upwards [ht.eventually (lt_mem_nhds hh)] with n hn
    exact Hessian.W_false fun he => hn.not_ge (threshold_of_bit ha he)
  rw [centralTrace,indicator_of_notMem (show (x,y)∉{p | threshold g p < σ l} from hh.not_gt),sub_zero]
  exact Eventually.of_forall fun n => Hessian.W_true (bit_of_lt ha ((hv n).trans_le hh))

lemma central_anti (ha : Alternating g) (l : I) : Antitone (centralTrace g l) := by
  intro p q hp
  by_cases hh : threshold g q < σ l
  · have he := (threshold_mono ha hp).trans_lt hh
    simp [centralTrace,hh,he]
  simpa [centralTrace,hh] using (ind_box {p | threshold g p<σ l} p).1

lemma mask (ha : Alternating g) (h : outDeg g (x,y) ≤ l) (hy : y < σ l) (hz : z < σ l) :
    centralTrace g l (x,z) = 1 := by
  have he : threshold g (x,z) ≤ y := le_of_not_gt fun e => cut_high ha h hz (bit_of_lt ha e)
  exact indicator_of_mem (show (x,z)∈{p | threshold g p<σ l} from he.trans_lt hy) _

lemma out_support (ha : Alternating g) (hx : x∈Ioo i (σ l)) (hy : y < σ l)
    (h : outDeg g (x,y) ≤ l) : x ∈ fullRows i (σ l) (centralTrace g l) := by
  refine ⟨hx,?_⟩
  have he : row i (σ l) (centralTrace g l) x = ∫ _ in Ioo i (σ l), (1:ℝ) :=
    setIntegral_congr_fun measurableSet_Ioo (fun _ hz => mask ha h hy hz.2)
  rw [he,setIntegral_const,smul_eq_mul,mul_one,massIoo (hx.1.trans hx.2).le]

lemma in_support (ha : Alternating g) (hx : x < σ l) (hy : y∈Ioo i (σ l))
    (h : inDeg g (x,y) ≤ l) : y ∈ fullCols i (σ l) (centralTrace g l) :=
  out_support (flipOuter_alt ha) hy hx h

#print axioms in_support
#print axioms middle_limit
end Colouring.Continuum.Strip
