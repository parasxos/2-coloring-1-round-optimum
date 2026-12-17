module

public import SharpLargeAverage

@[expose] public section


/-! A12 §6. The affine slot identities on two overlapping triples
give the pointwise limit of the sum of changes to the payoff. -/
open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Large
open Colouring.Tree

variable {g h : Rule} {l r x : I} {F : Q → ℝ}

def reward (h : Rule) (v : Q) :=
  bits h (order4 v).2 - bits h (Tree.left (order4 v))*bits h (order4 v).2

lemma field_reward (h : Rule) (v : Q) :
    field 1 (event h) v = reward h v - (M (event h)-Tree.J (event h)) := by
  by_cases hp : (order4 v).2 ∈ event h <;> by_cases hq : Tree.left (order4 v) ∈ event h <;>
    simp [reward,field,payoff,indicator,bits,both,hp,hq]

lemma reward_int (hh : Measurable h) : Integrable (reward h) volume := by
  have he : reward h = fun v => field 1 (event h) v + (M (event h)-Tree.J (event h)) := by
    funext v
    rw [field_reward,sub_add_cancel]
  rw [he]
  exact (field_bounded hh).int.add (integrable_const _)

lemma int_reward (hh : Measurable h) : (∫ v, reward h v) = M (event h) - Tree.J (event h) := by
  have he := field_zero (event_meas hh) 1
  simp_rw [field_reward] at he
  rw [integral_sub (reward_int hh) (integrable_const _),integral_const,
    probReal_univ,one_smul] at he
  exact sub_eq_zero.mp he

lemma delta_reward (h : Rule) (v : Q) (i : Fin 4) (l r x : I) :
    delta l r x (field 1 (event h)) i v =
      reward h (replaceOne l r x i v) - reward h v := by
  rw [delta,field_reward,field_reward,sub_sub_sub_cancel_right]

lemma linear {v:Q} (hp : Step g h l r x (Tree.left (order4 v)))
    (hq : Step g h l r x (order4 v).2) :
    changeSum l r x (field 1 (event h)) v = reward (trial g h r (σ l)) v - reward h v := by
  have he := Move.double hp hq
  have hd := Move.single hq
  rw [changeSum,Fin.sum_univ_four]
  simp only [delta_reward,reward,replaceOne,put,order4,Tree.left,Function.update,
    Fin.reduceEq,Fin.isValue,↓reduceDIte]
  simp only [order4,Tree.left] at he hd
  linarith only [he,hd]

lemma change_bound {C : ℝ} (hb : ∀ v, |F v| ≤ C) (l r x : I) (v:Q) :
    ‖changeSum l r x F v‖ ≤ 4*(C+C) := by
  rw [Real.norm_eq_abs,changeSum]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine (Finset.sum_le_sum (g:=fun _ => C+C) fun i _ =>
    (abs_sub ..).trans (add_le_add (hb _) (hb _))).trans ?_
  simp [mul_add]

lemma converge {ι:ℕ→I} (hh : Measurable h)
    (hs : ∀ᵐ v:T, ∀ᶠ n in atTop, Step g h l r (ι n) v) :
    Tendsto (fun n => ∫ v, changeSum l r (ι n) (field 1 (event h)) v) atTop
      (𝓝 (∫ v, reward (trial g h r (σ l)) v - reward h v)) := by
  have hb := field_bounded hh
  obtain ⟨C,hC⟩ := hb.bound
  refine tendsto_integral_of_dominated_convergence (fun _ => 4*(C+C))
    (fun n => (integrable_finsetSum _ (fun i _ =>
      delta_int hb l r (ι n) i)).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · exact fun n => Eventually.of_forall (change_bound hC l r (ι n))
  have mp : MeasurePreserving (fun v:Q => Tree.left (order4 v)) volume volume :=
    (measurePreserving_snd.comp rot_pres).comp order4_pres
  filter_upwards [mp.quasiMeasurePreserving.ae hs,Removal.tail_pres.quasiMeasurePreserving.ae hs]
    with v hv hw
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [hv,hw] with n hn hm
  exact linear (v:=v) hn hm

#print axioms converge
end Colouring.Continuum.Large
