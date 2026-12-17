module

public import Low
public import Limits
public import SharpChord

@[expose] public section


open MeasureTheory Set Filter Topology
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

def ind {X : Type} (s : Set X) (x : X) : ℝ := s.indicator 1 x
lemma ind_bounds {X : Type} (s : Set X) (x : X) : ind s x ∈ Icc (0:ℝ) 1 := by
  simp [ind,indicator]; split <;> norm_num

def L (f : Rule) (x y : I) := ind (leftLow f) (x,y)
def B (f : Rule) (x y : I) := ind (centerLow f) (x,y)
def R (f : Rule) (x y : I) := ind (rightLow f) (x,y)

variable {f : Rule} {t : ℕ → I}

lemma left_lim (ha : Alternating f) (hp : ∀ n, 0 < t n) (ht : Tendsto t atTop (𝓝 0))
    (x y : I) (hx : 0 < x) :
    Tendsto (fun n => bits f (t n,x,y)) atTop (𝓝 (L f x y)) := by
  apply tendsto_const_nhds.congr'
  by_cases h : ∀ z : I, 0 < z → f (z,x,y) = true
  · exact Eventually.of_forall fun n => by
      dsimp only
      rw [L,ind,indicator_of_mem (show (x,y) ∈ leftLow f from ⟨hx,h⟩),
        bits,indicator_of_mem (show (t n,x,y) ∈ event f from h _ (hp n))]
      rfl
  · have hh : (x,y) ∉ leftLow f := fun e => h e.2
    push Not at h
    obtain ⟨z,hz,he⟩ := h
    filter_upwards [ht.eventually (gt_mem_nhds hz)] with n hn
    have hg : (t n,x,y) ∉ event f := fun e => he (Bool.le_iff_imp.mp (ha hn.le le_rfl le_rfl) e)
    rw [L,ind,indicator_of_notMem hh,bits,indicator_of_notMem hg]

lemma right_lim (ha : Alternating f) (hp : ∀ n, 0 < t n) (ht : Tendsto t atTop (𝓝 0))
    (x y : I) (hx : 0 < x) :
    Tendsto (fun n => bits f (y,x,t n)) atTop (𝓝 (R f x y)) := by
  apply tendsto_const_nhds.congr'
  by_cases h : ∀ z : I, 0 < z → f (y,x,z) = true
  · exact Eventually.of_forall fun n => by
      dsimp only
      rw [R,ind,indicator_of_mem (show (x,y) ∈ rightLow f from ⟨hx,h⟩),
        bits,indicator_of_mem (show (y,x,t n) ∈ event f from h _ (hp n))]
      rfl
  · have hh : (x,y) ∉ rightLow f := fun e => h e.2
    push Not at h
    obtain ⟨z,hz,he⟩ := h
    filter_upwards [ht.eventually (gt_mem_nhds hz)] with n hn
    have hg : (y,x,t n) ∉ event f := fun e => he (Bool.le_iff_imp.mp (ha le_rfl le_rfl hn.le) e)
    rw [R,ind,indicator_of_notMem hh,bits,indicator_of_notMem hg]

lemma center_lim (ha : Alternating f) (hp : ∀ n, 0 < t n) (ht : Tendsto t atTop (𝓝 0))
    (x y : I) (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun n => bits f (x,t n,y)) atTop (𝓝 (B f x y)) := by
  apply tendsto_const_nhds.congr'
  by_cases h : (0:I) < threshold f (x,y)
  · filter_upwards [ht.eventually (gt_mem_nhds h)] with n hn
    rw [B,ind,indicator_of_mem (show (x,y) ∈ centerLow f from Or.inr (Or.inr h)),
      bits,indicator_of_mem (show (x,t n,y) ∈ event f from bit_of_lt ha hn)]
    rfl
  · have hh : (x,y) ∉ centerLow f := by simp [centerLow,h,hx.ne',hy.ne']
    exact Eventually.of_forall fun n => by
      dsimp only
      have hg : (x,t n,y) ∉ event f := fun e => h (threshold_pos ha (hp n) e)
      rw [B,ind,indicator_of_notMem hh,bits,indicator_of_notMem hg]

lemma limit_cost (hf : Measurable f) (ha : Alternating f)
    (hp : ∀ n, 0 < t n) (ht : Tendsto t atTop (𝓝 0)) {τ : ℝ}
    (hc : ∀ n, Sharp.overlapShell (bits f) (t n) <
      τ*(Sharp.meanShell (bits f) (t n) - (1-(t n:ℝ))^2)) :
    ((∫ x, (∫ y, L f x y)*(∫ z, B f z x)) + ∫ x, (∫ y, R f x y)*(∫ z, B f x z)) ≤
      τ*((∫ x, ∫ y, L f x y)+(∫ x, ∫ y, R f x y)+(∫ x, ∫ y, B f x y)-1) := by
  have hm : Measurable (show I × I × I → ℝ from bits f) := bits_meas hf
  have ha1 := moving_two ht (f := fun n x y => bits f (t n,x,y)) (g := L f)
    (fun n => by unfold Function.uncurry; exact hm.comp (by fun_prop))
    (fun _ _ _ => bits_bounds _ _) (fun x y hx _ => left_lim ha hp ht x y hx)
  have ha2 := moving_two ht (f := fun n x y => bits f (x,t n,y)) (g := B f)
    (fun n => by unfold Function.uncurry; exact hm.comp (by fun_prop))
    (fun _ _ _ => bits_bounds _ _) (center_lim ha hp ht)
  have ha3 := moving_two ht (f := fun n x y => bits f (y,x,t n)) (g := R f)
    (fun n => by unfold Function.uncurry; exact hm.comp (by fun_prop))
    (fun _ _ _ => bits_bounds _ _) (fun x y hx _ => right_lim ha hp ht x y hx)
  have hb (x y) : bits f x * bits f y ∈ Icc (0:ℝ) 1 := by
    obtain ⟨hx,hx'⟩ := bits_bounds f x
    obtain ⟨hy,hy'⟩ := bits_bounds f y
    exact ⟨mul_nonneg hx hy,(mul_le_of_le_one_left hy hx').trans hy'⟩
  have hc1 := moving_three ht
    (f := fun n x y z => bits f (t n,x,y)*bits f (z,t n,x))
    (g := fun x y z => L f x y * B f z x)
    (fun _ => (hm.comp (by fun_prop)).mul (hm.comp (by fun_prop)))
    (fun _ _ _ _ => hb _ _) (fun x y z hx _ hz =>
      (left_lim ha hp ht x y hx).mul (center_lim ha hp ht z x hz hx))
  have hc2 := moving_three ht
    (f := fun n x y z => bits f (y,x,t n)*bits f (x,t n,z))
    (g := fun x y z => R f x y * B f x z)
    (fun _ => (hm.comp (by fun_prop)).mul (hm.comp (by fun_prop)))
    (fun _ _ _ _ => hb _ _) (fun x y z hx _ hz =>
      (right_lim ha hp ht x y hx).mul (center_lim ha hp ht x z hx hz))
  have hz : Tendsto (fun n => (t n:ℝ)) atTop (𝓝 0) :=
    (continuous_subtype_val.tendsto _).comp ht
  have hh := le_of_tendsto_of_tendsto' (hc1.add hc2)
    ((((ha1.add ha2).add ha3).sub ((hz.const_sub 1).pow 2)).const_mul τ) (fun n => (hc n).le)
  simp only [integral_const_mul, integral_mul_const, sub_zero,one_pow] at hh
  linarith only [hh]
end Colouring.Continuum
