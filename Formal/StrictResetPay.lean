module

public import StrictResetData
public import TreeKernelCommon

@[expose] public section


/-! A09. Translate the infinitesimal ordered-pair gain to payoffs
for ordinary sets of incoming and outgoing actions. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.ResetData
open PairStep Hessian
variable {g : Rule} {A B : Set I} {x y : I}

def pay (g : Rule) (x y : I) (A B : Set I) :=
  volume.real A + volume.real B - volume.real A * volume.real B -
    (∫ z in A, N g z x) - (∫ z in B, D g y z)

def inc (g : Rule) (x y : I) := {z | g (z,x,y) = true}
def outSet (g : Rule) (x y : I) := {z | g (x,y,z) = true}

lemma inc_meas (hg : Measurable g) (x y : I) : MeasurableSet (inc g x y) :=
  (event_meas hg).preimage (measurable_id.prodMk measurable_const)
lemma out_meas (hg : Measurable g) (x y : I) : MeasurableSet (outSet g x y) :=
  (event_meas hg).preimage (measurable_const.prodMk (measurable_const.prodMk measurable_id))

lemma n_int (hg : Measurable g) (x : I) : Integrable (fun z => N g z x) volume :=
  ((N_bd hg).comp (measurable_id.prodMk measurable_const)).int
lemma d_int (hg : Measurable g) (y : I) : Integrable (fun z => D g y z) volume :=
  ((D_bd hg).comp (measurable_const.prodMk measurable_id)).int

lemma pay_orig (hg : Measurable g) (x y : I) :
    pay g x y (inc g x y) (outSet g x y) = K g x y := by
  have he : (∫ z in inc g x y, N g z x) = Hessian.charge (flipOuter g) y x := by
    rw [← integral_indicator (inc_meas hg x y)]
    apply integral_congr_ae
    filter_upwards with z
    change (inc g x y).indicator (fun z => N g z x) z = W g z x y * N g z x
    by_cases h : g (z,x,y)=true
    · rw [indicator_of_mem (show z ∈ inc g x y from h),W_one h,one_mul]
    rw [indicator_of_notMem (show z ∉ inc g x y from h),W_zero h,zero_mul]
  have hw : (∫ z in outSet g x y, D g y z) = Hessian.charge g x y := by
    rw [← integral_indicator (out_meas hg x y)]
    apply integral_congr_ae
    filter_upwards with z
    by_cases h : g (x,y,z)=true
    · rw [indicator_of_mem (show z ∈ outSet g x y from h),W_one h,one_mul]
    rw [indicator_of_notMem (show z ∉ outSet g x y from h),W_zero h,zero_mul]
  rw [pay,he,hw,K]
  change N g x y+D g x y-N g x y*D g x y-_-_ = _
  ring

lemma response (hg : Measurable g) (ho : Optimal 0 g)
    (U V : PairStep.P → Set I) (hu : MeasurableSet {z : PairStep.P × I | z.2 ∈ U z.1})
    (hv : MeasurableSet {z : PairStep.P × I | z.2 ∈ V z.1}) :
    ∀ᵐ p:PairStep.P, pay g p.1 p.2 (U p) (V p) ≤ K g p.1 p.2 := by
  have he := ordered_response hg (τ:=1) (by norm_num;exact ho) U V hu hv
  filter_upwards [he] with p hp
  rw [one_mul,one_mul] at hp
  change pay g p.1 p.2 (U p) (V p) ≤ N g p.1 p.2+D g p.1 p.2-N g p.1 p.2*D g p.1 p.2-
      Hessian.charge (flipOuter g) p.2 p.1-Hessian.charge g p.1 p.2 at hp
  unfold K
  linarith only [hp]

lemma gain_eq (hg : Measurable g) (ha : MeasurableSet A) (hb : MeasurableSet B) (p : PairStep.P) :
    PairStep.gain 0 g (trial inward (fun _ => A)) (trial outward (fun _ => B)) p =
      pay g p.1 p.2 A B - K g p.1 p.2 := by
  obtain ⟨h₁,h₂⟩ := row_change hg inward (U:=fun _ => A) (ha.preimage measurable_snd)
    1 (D g p.1 p.2) p (n_int hg p.1) (fun _ => rfl)
  obtain ⟨h₃,h₄⟩ := row_change hg outward (U:=fun _ => B) (hb.preimage measurable_snd)
    1 (N g p.1 p.2) p (d_int hg p.2) (fun _ => add_comm _ _)
  rw [show (2-2*(1:ℝ))=0 by norm_num] at h₂ h₄
  rw [PairStep.gain,h₁,h₂,h₃,h₄]
  change (1-D g p.1 p.2)*(volume.real A-N g p.1 p.2) - (∫ z in A, N g z p.1) +
      Hessian.charge (flipOuter g) p.2 p.1 +
      ((1-N g p.1 p.2)*(volume.real B-D g p.1 p.2) - (∫ z in B, D g p.2 z) +
        Hessian.charge g p.1 p.2) -
      (volume.real A-N g p.1 p.2)*(volume.real B-D g p.1 p.2) = _
  unfold pay K
  ring

#print axioms gain_eq
end Colouring.Continuum.ResetData
