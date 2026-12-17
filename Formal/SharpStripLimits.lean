module

public import SharpStripPrice

@[expose] public section


/-! A07. Dominated convergence for the two collision prices at the
right edge of a residual interval. The sampled ranks may obey any
specified list of almost-everywhere properties. -/

open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
open Collapse (Bounded bbits)

variable {g : Rule} {i j l x y : I}

lemma sample {P : I → Prop} (h : i<j) (hp : ∀ᵐ b:I, P b) :
    ∃ t : ℕ → I, (∀ n, t n∈Ioo i j) ∧ Tendsto t atTop (𝓝 j) ∧ ∀ n, P (t n) := by
  obtain ⟨v,_,hv,hv'⟩ := exists_seq_strictMono_tendsto' h
  have he (n : ℕ) : ∃ t : I, t∈Ioo (v n) j ∧ P t := by
    have hm : volume (Ioo (v n) j) ≠ 0 := by
      rw [unitInterval.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hv n).2)).ne'
    exact Measure.exists_mem_of_measure_ne_zero_of_ae hm (ae_restrict_of_ae hp)
  choose t ht ht' using he
  exact ⟨t,fun n => ⟨(hv n).1.trans (ht n).1,(ht n).2⟩,
    tendsto_of_tendsto_of_tendsto_of_le_of_le hv' tendsto_const_nhds
      (fun n => (ht n).1.le) (fun n => (ht n).2.le),ht'⟩

def inMiss (g : Rule) (l y x : I) := ∫ z in Ioo (lowerCut g) (σ l), 1-bits g (z,y,x)
def outMiss (g : Rule) (l y x : I) := ∫ z in Ioo (lowerCut g) (σ l), 1-bits g (y,x,z)

private lemma miss_limit {S : Set I} {V : ℕ → I → ℝ} {w : I → ℝ}
    (hm : ∀ n, Measurable (V n)) (hb : ∀ n z, V n z ∈ Icc (0:ℝ) 1)
    (ht : ∀ z, ∀ᶠ n in atTop, V n z=1-w z) :
    Tendsto (fun n => ∫ z in S, 1-V n z) atTop (𝓝 (∫ z in S, w z)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · exact fun n => (measurable_const.sub (hm n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hb n z).2)]
    exact sub_le_self _ (hb n z).1
  filter_upwards with z
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [ht z] with n hn
  rw [hn,sub_sub_cancel]

lemma in_limit (hg : Measurable g) (ha : Alternating g) {v : ℕ → I}
    (hv : ∀ n, v n<σ l) (ht : Tendsto v atTop (𝓝 (σ l))) (y : I) :
    Tendsto (fun n => inMiss g l y (v n)) atTop
      (𝓝 (col (lowerCut g) (σ l) (outgoingTrace g l) y)) :=
  miss_limit (V:=fun n z => bits g (z,y,v n)) (w:=fun z => outgoingTrace g l (z,y))
    (fun _ => (bits_meas hg).comp (by fun_prop)) (fun _ _ => bits_bounds _ _)
    (fun z => incident_limit ha hv ht z y)

lemma out_limit (hg : Measurable g) (ha : Alternating g) {v : ℕ → I}
    (hv : ∀ n, v n<σ l) (ht : Tendsto v atTop (𝓝 (σ l))) (y : I) :
    Tendsto (fun n => outMiss g l y (v n)) atTop
      (𝓝 (row (lowerCut g) (σ l) (centralTrace g l) y)) :=
  miss_limit (V:=fun n z => bits g (y,v n,z)) (w:=fun z => centralTrace g l (y,z))
    (fun _ => (bits_meas hg).comp (by fun_prop)) (fun _ _ => bits_bounds _ _)
    (fun z => middle_limit ha hv ht y z)

lemma in_floor {F G : I → ℝ} (hF : Bounded F) (hG : Bounded G)
    (hFg : ∀ z, 0 ≤ F z) (hi : i ≤ j)
    (he : ∀ᵐ z, (z ∈ Ioo i j → F z = G z) ∧ (j<z → F z=1)) :
    1-(i:ℝ)-(∫ z in Ioo i j, 1-G z) ≤ ∫ z, F z := by
  have hm := setIntegral_le_integral (s:=Ioo i (1:I)) hF.int (Eventually.of_forall hFg)
  have hc : (∫ z in Ioo i j, F z) = ∫ z in Ioo i j, G z :=
    setIntegral_congr_ae measurableSet_Ioo (he.mono fun _ h => h.1)
  have hp : (∫ z in Ioo j (1:I), F z) = ∫ _ in Ioo j (1:I), (1:ℝ) :=
    setIntegral_congr_ae measurableSet_Ioo (he.mono fun _ h hz => h.2 hz.1)
  rw [split_interval hF.int hi j.2.2,hc,hp,setIntegral_const,smul_eq_mul,massIoo j.2.2,
    show ((1:I):ℝ)=1 from rfl] at hm
  rw [integral_sub (integrable_const _) hG.int.integrableOn,setIntegral_const,smul_eq_mul,massIoo hi]
  linarith only [hm]

lemma out_ceiling {F G : I → ℝ} (hF : Bounded F) (_hG : Bounded G)
    (hFg : ∀ z, F z ≤ 1) (hi : x ≤ i)
    (he : ∀ᵐ z, (z ∈ Ioo i j → F z = G z) ∧ (z<x → F z=0)) :
    (∫ z, F z) ≤ 1-(x:ℝ)-(∫ z in Ioo i j, 1-G z) := by
  have hs : Disjoint (Iio x) (Ioo i j) :=
    disjoint_left.mpr fun _ l r => (hi.trans_lt r.1).not_gt l
  have h0 := (Bounded.sub (Bounded.const 1) hF).int
  have hm := setIntegral_le_integral (s:=Iio x ∪ Ioo i j) h0
    (Eventually.of_forall fun z => sub_nonneg.mpr (hFg z))
  have hc : (∫ z in Ioo i j, 1-F z) = ∫ z in Ioo i j, 1-G z :=
    setIntegral_congr_ae measurableSet_Ioo (he.mono fun _ h hz => congrArg (1-·) (h.1 hz))
  have hp : (∫ z in Iio x, 1-F z) = ∫ _ in Iio x, (1:ℝ) :=
    setIntegral_congr_ae measurableSet_Iio (he.mono fun _ h hz => by rw [h.2 hz,sub_zero])
  rw [setIntegral_union hs measurableSet_Ioo h0.integrableOn h0.integrableOn,hc,hp,setIntegral_const,
    smul_eq_mul,massIio,integral_sub (integrable_const _) hF.int,integral_const,probReal_univ,one_smul] at hm
  linarith only [hm]

#print axioms in_limit
#print axioms out_ceiling
end Colouring.Continuum.Strip
