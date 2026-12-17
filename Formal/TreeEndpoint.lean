module

public import TreeInsertion

@[expose] public section


/-!
M04. The first and last ordinary types are one-sided limits. These formulas
use neither the function value at a prescribed boundary nor the evaluation
of two separate sections at a common jump.
-/

open MeasureTheory Set Filter
open scoped unitInterval Topology

noncomputable section
namespace Colouring.Tree
open Colouring.Continuum

structure Actions where
  L : I → I → Bool
  C : I → I → Bool
  R : I → I → Bool

def actions (f : Continuum.Rule) (x : I) : Actions :=
  ⟨fun a b => f (x,a,b),fun a b => f (a,x,b),fun a b => f (a,b,x)⟩

private abbrev Y := Fin 3 → I
def avg (g : (Fin 3 → I) → Bool) : ℝ := ∫ y, if g y then (1:ℝ) else 0

def actionScore (τ : ℝ) (f : Continuum.Rule) (p : Actions) : ℝ :=
  τ*(avg (fun y => p.L (y 1) (y 2)) + avg (fun y => p.C (y 1) (y 2)) +
    avg (fun y => p.R (y 1) (y 2))) -
  (avg (fun y => p.L (y 0) (y 1) && f (y 0,y 1,y 2)) +
    avg (fun y => p.C (y 0) (y 1) && p.L (y 1) (y 2)) +
    avg (fun y => p.R (y 0) (y 1) && p.C (y 1) (y 2)) +
    avg (fun y => f (y 0,y 1,y 2) && p.R (y 1) (y 2)))

theorem score_eq (τ : ℝ) (f : Continuum.Rule) (x : I) :
    actionScore τ f (actions f x) = clone τ (event f) x := by
  have hm : meanField (event f) = fun p => if f (p 1,p 2,p 3) then (1:ℝ) else 0 := by
    funext p
    cases h : f (p 1,p 2,p 3) <;> simp [meanField,event,indicator,h]
  have hj : jointField (event f) =
      fun p => if f (p 0,p 1,p 2) && f (p 1,p 2,p 3) then (1:ℝ) else 0 := by
    funext p
    simp [jointField,event,indicator,both,order4,left]
  simp only [clone,hm,hj,Fin.sum_univ_three,Fin.sum_univ_four]
  rfl

private lemma avg_lim {l : Filter I} [l.IsCountablyGenerated]
    {F : I → Y → Bool} {g : Y → Bool} (hf : ∀ x, Measurable (F x))
    (h : ∀ y, ∀ᶠ x in l, F x y = g y) :
    Tendsto (fun x => avg (F x)) l (𝓝 (avg g)) := by
  unfold avg
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall fun x =>
      (Measurable.ite (measurableSet_eq_fun (hf x) measurable_const)
        measurable_const measurable_const).aestronglyMeasurable
  · filter_upwards with x
    filter_upwards with y
    split <;> norm_num
  · exact integrable_const _
  · filter_upwards with y
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [h y] with x hx
    rw [hx]

private lemma event_bool {X : Type} [MeasurableSpace X] {f g : X → Bool}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => f x && g x) :=
  (measurable_of_finite (fun x : Bool × Bool => x.1 && x.2)).comp (hf.prodMk hg)

theorem action_lim (τ : ℝ) {f : Continuum.Rule} (hf : Measurable f)
    {l : Filter I} [l.IsCountablyGenerated] {p : Actions}
    (hl : ∀ a b, ∀ᶠ x in l, f (x,a,b) = p.L a b)
    (hc : ∀ a b, ∀ᶠ x in l, f (a,x,b) = p.C a b)
    (hr : ∀ a b, ∀ᶠ x in l, f (a,b,x) = p.R a b) :
    Tendsto (fun x => actionScore τ f (actions f x)) l (𝓝 (actionScore τ f p)) := by
  have hcomp {u : Y → Triple} (hu : Measurable u) : Measurable fun y => f (u y) := hf.comp hu
  unfold actionScore actions
  refine Tendsto.sub (Tendsto.const_mul τ (Tendsto.add (Tendsto.add ?_ ?_) ?_))
    (Tendsto.add (Tendsto.add (Tendsto.add ?_ ?_) ?_) ?_)
  · exact avg_lim (by intro; apply hcomp; fun_prop) (fun y => hl _ _)
  · exact avg_lim (by intro; apply hcomp; fun_prop) (fun y => hc _ _)
  · exact avg_lim (by intro; apply hcomp; fun_prop) (fun y => hr _ _)
  · apply avg_lim (by intro; apply event_bool <;> apply hcomp <;> fun_prop)
    intro y
    filter_upwards [hl (y 0) (y 1)] with x hx
    simp [hx]
  · apply avg_lim (by intro; apply event_bool <;> apply hcomp <;> fun_prop)
    intro y
    filter_upwards [hc (y 0) (y 1), hl (y 1) (y 2)] with x hx hx'
    simp [hx,hx']
  · apply avg_lim (by intro; apply event_bool <;> apply hcomp <;> fun_prop)
    intro y
    filter_upwards [hr (y 0) (y 1), hc (y 1) (y 2)] with x hx hx'
    simp [hx,hx']
  · apply avg_lim (by intro; apply event_bool <;> apply hcomp <;> fun_prop)
    intro y
    filter_upwards [hr (y 1) (y 2)] with x hx
    simp [hx]

open Classical in
def allOn (S : Set I) (g : I → Bool) : Bool := decide (∀ x ∈ S, g x = true)
open Classical in
def someOn (S : Set I) (g : I → Bool) : Bool := decide (∃ x ∈ S, g x = true)

def bottom (f : Continuum.Rule) : Actions :=
  ⟨fun a b => allOn (Ioi 0) (fun x => f (x,a,b)),
   fun a b => someOn (Ioi 0) (fun x => f (a,x,b)),
   fun a b => allOn (Ioi 0) (fun x => f (a,b,x))⟩

def top (f : Continuum.Rule) : Actions :=
  ⟨fun a b => someOn (Iio 1) (fun x => f (x,a,b)),
   fun a b => allOn (Iio 1) (fun x => f (a,x,b)),
   fun a b => someOn (Iio 1) (fun x => f (a,b,x))⟩

private lemma all_lim {S : Set I} {x : I} (g : I → Bool)
    (h : ∀ y ∈ S, ∀ᶠ z in 𝓝[S] x, g z ≤ g y) :
    ∀ᶠ z in 𝓝[S] x, g z = allOn S g := by
  classical
  by_cases he : ∀ y ∈ S, g y = true
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (he z hz).trans (decide_eq_true he).symm
  · have e := he
    push Not at he
    obtain ⟨y,hy,hy'⟩ := he
    filter_upwards [h y hy] with z hz
    have H := bot_unique (show g z ≤ false by simpa [hy'] using hz)
    exact H.trans (decide_eq_false e).symm

private lemma some_lim {S : Set I} {x : I} (g : I → Bool)
    (h : ∀ y ∈ S, ∀ᶠ z in 𝓝[S] x, g y ≤ g z) :
    ∀ᶠ z in 𝓝[S] x, g z = someOn S g := by
  by_cases he : ∃ y ∈ S, g y = true
  · obtain ⟨y,hy,hy'⟩ := he
    filter_upwards [h y hy] with z hz
    have H := Bool.le_iff_imp.mp hz hy'
    simp [someOn,H,show ∃ y ∈ S, g y = true from ⟨y,hy,hy'⟩]
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have H : g z ≠ true := fun h => he ⟨z,hz,h⟩
    simp [someOn,he,H]

lemma bottom_lim (τ : ℝ) {f : Continuum.Rule} (hf : Measurable f) (ha : Alternating f) :
    Tendsto (fun x => actionScore τ f (actions f x)) (𝓝[>] 0) (𝓝 (actionScore τ f (bottom f))) := by
  have H (y : I) (hy : y ∈ Ioi (0:I)) : ∀ᶠ z in 𝓝[>] (0:I), z < y :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hy)
  exact action_lim τ hf
    (fun a b => all_lim (fun x => f (x,a,b))
      (fun y hy => (H y hy).mono fun _ hz => ha hz.le le_rfl le_rfl))
    (fun a b => some_lim (fun x => f (a,x,b))
      (fun y hy => (H y hy).mono fun _ hz => ha le_rfl hz.le le_rfl))
    (fun a b => all_lim (fun x => f (a,b,x))
      (fun y hy => (H y hy).mono fun _ hz => ha le_rfl le_rfl hz.le))

lemma top_lim (τ : ℝ) {f : Continuum.Rule} (hf : Measurable f) (ha : Alternating f) :
    Tendsto (fun x => actionScore τ f (actions f x)) (𝓝[<] 1) (𝓝 (actionScore τ f (top f))) := by
  have H (y : I) (hy : y ∈ Iio (1:I)) : ∀ᶠ z in 𝓝[<] (1:I), y < z :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hy)
  exact action_lim τ hf
    (fun a b => some_lim (fun x => f (x,a,b))
      (fun y hy => (H y hy).mono fun _ hz => ha hz.le le_rfl le_rfl))
    (fun a b => all_lim (fun x => f (a,x,b))
      (fun y hy => (H y hy).mono fun _ hz => ha le_rfl hz.le le_rfl))
    (fun a b => some_lim (fun x => f (a,b,x))
      (fun y hy => (H y hy).mono fun _ hz => ha le_rfl le_rfl hz.le))

theorem Best.endpoints {τ : ℝ} {f : Continuum.Rule} (h : Best τ (event f))
    (hf : Measurable f) (ha : Alternating f) :
    actionScore τ f (bottom f) = 3*τ*M (event f) - 4*J (event f) ∧
    actionScore τ f (top f) = 3*τ*M (event f) - 4*J (event f) := by
  let c := 3*τ*M (event f) - 4*J (event f)
  let A := {x : I | actionScore τ f (actions f x) = c ∧ 0 < x ∧ x < 1}
  have ae : ∀ᵐ x : I, x ∈ A := by
    filter_upwards [h.clone_constant (event_meas hf), volume.ae_ne (0:I), volume.ae_ne (1:I)]
      with x hx h₀ h₁
    exact ⟨(score_eq τ f x).trans hx, lt_of_le_of_ne (show (0:I) ≤ x from x.2.1) h₀.symm,
      lt_of_le_of_ne (show x ≤ (1:I) from x.2.2) h₁⟩
  have hd : Dense A := by
    intro x
    rw [mem_closure_iff_nhds]
    intro U hu
    have H {a b : I} (hab : a < b) (hs : Ioo a b ⊆ U) : (U ∩ A).Nonempty := by
      have hv : volume (Ioo a b) ≠ 0 := by
        rw [unitInterval.volume_Ioo]
        exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (show (a:ℝ) < b from hab))).ne'
      obtain ⟨z,hz,hz'⟩ := ((frequently_ae_mem_iff.mpr hv).and_eventually ae).exists
      exact ⟨z,hs hz,hz'⟩
    rcases lt_or_ge x 1 with hx|hx
    · obtain ⟨_,hy,hs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hx).mp
        (mem_nhdsWithin_of_mem_nhds hu)
      exact H hy hs
    · obtain ⟨_,hy,hs⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (zero_lt_one.trans_le hx)).mp
        (mem_nhdsWithin_of_mem_nhds hu)
      exact H hy hs
  have aux {a : I} {S : Set I} (hs : A ⊆ S) {v : ℝ}
      (hl : Tendsto (fun x => actionScore τ f (actions f x)) (𝓝[S] a) (𝓝 v)) :
      v = c := by
    have : (𝓝[A] a).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hd a)
    exact tendsto_nhds_unique (hl.mono_left (nhdsWithin_mono a hs))
      (tendsto_nhds_of_eventually_eq ((show ∀ᶠ x in 𝓝[A] a, x ∈ A from
        self_mem_nhdsWithin).mono fun _ hx => hx.1))
  exact ⟨aux (fun _ hx => hx.2.1) (bottom_lim τ hf ha),aux (fun _ hx => hx.2.2) (top_lim τ hf ha)⟩

end Colouring.Tree
#print axioms Colouring.Tree.Best.endpoints
