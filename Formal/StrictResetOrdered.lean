module

public import StrictResetApply
public import StrictResetCap

@[expose] public section


/-! A09. Fill the missing outgoing actions above a common price
threshold and remove all incoming actions below the pure prefix.
A short interval of uncontrolled incoming prices is allowed. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ResetData Hessian
variable {g : Rule} {i j q m t T' w : I}

def filled (g : Rule) (T' i j : I) := outSet g i j ∪ Ioi T'

lemma ordered_fill (hg : Measurable g) (ho : Optimal 0 g) (m T' : I) :
    ∀ᵐ p : Pair, pay g p.1 p.2 (Ioi m) (filled g T' p.1 p.2) ≤
      pay g p.1 p.2 (inc g p.1 p.2) (outSet g p.1 p.2) := by
  simp_rw [pay_orig hg]
  exact ResetData.response hg ho (fun _ => Ioi m) (fun p => filled g T' p.1 p.2) (measurableSet_Ioi.preimage measurable_snd)
    (((event_meas hg).preimage (measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk measurable_snd))).union
        ((measurableSet_Ioi (a:=T')).preimage measurable_snd))

lemma fill_income {ε : ℝ} (hε : 0 ≤ ε) (hg : Measurable g) (hw : w ≤ m)
    (hi : ∀ᵐ x:I, (m<x → g (x,i,j) = true) ∧ (g (x,i,j) = true → q<x))
    (hn : ∀ᵐ x:I, q<x → x<w → 1-(q:ℝ)-ε ≤ N g x i) :
    (1-(q:ℝ)-ε)*(N g i j - (1-(m:ℝ)))-((m:ℝ)-w) ≤
      (∫ x in inc g i j, N g x i) - (∫ x in Ioi m, N g x i) := by
  let c := 1-(q:ℝ)-ε
  have ha := inc_meas hg i j
  have ii := n_int hg i
  have he : (∫ x, (inc g i j).indicator (fun _ => c) x -
      (Ioi m).indicator (fun _ => c) x - (Ioo w m).indicator (1:I → ℝ) x) ≤
      ∫ x, (inc g i j).indicator (fun z => N g z i) x -
        (Ioi m).indicator (fun z => N g z i) x := by
    refine integral_mono_ae ((((integrable_const c).indicator ha).sub
      ((integrable_const c).indicator measurableSet_Ioi)).sub
        ((integrable_const _).indicator measurableSet_Ioo))
      ((ii.indicator ha).sub (ii.indicator measurableSet_Ioi)) ?_
    filter_upwards [hi,hn,volume.ae_ne w,volume.ae_ne m] with x hx hx' h₀ h₁
    by_cases h : x∈Ioi m
    · have h' : x∈inc g i j := hx.1 h
      simp only [indicator_of_mem h,indicator_of_mem h',
        indicator_of_notMem (show x ∉ Ioo w m from fun e => e.2.not_gt h),sub_self,le_refl]
    rw [indicator_of_notMem h,indicator_of_notMem h,sub_zero,sub_zero]
    by_cases h' : x∈inc g i j
    · rw [indicator_of_mem h',indicator_of_mem h']
      rcases lt_or_gt_of_ne h₀ with he|he
      · rw [indicator_of_notMem (show x∉Ioo w m from fun e => he.not_gt e.1),sub_zero]
        exact hx' (hx.2 h') he
      rw [indicator_of_mem (show x∈Ioo w m from ⟨he,lt_of_le_of_ne (le_of_not_gt h) h₁⟩),
        Pi.one_apply]
      unfold c
      linarith only [hε,q.2.1,show 0≤N g x i from measureReal_nonneg]
    rw [indicator_of_notMem h',indicator_of_notMem h',zero_sub]
    exact neg_nonpos.mpr (indicator_nonneg (fun _ _ => zero_le_one) _)
  erw [integral_sub (((integrable_const c).indicator ha).sub
    ((integrable_const c).indicator measurableSet_Ioi)) ((integrable_const _).indicator measurableSet_Ioo),
    integral_sub ((integrable_const c).indicator ha) ((integrable_const c).indicator measurableSet_Ioi),
    integral_sub (ii.indicator ha) (ii.indicator measurableSet_Ioi),
    integral_indicator ha,integral_indicator measurableSet_Ioi,integral_indicator_one measurableSet_Ioo,
    integral_indicator ha,integral_indicator measurableSet_Ioi,setIntegral_const,smul_eq_mul,
    setIntegral_const,smul_eq_mul,length,massIoo hw] at he
  rw [mul_sub,mul_comm _ (N _ _ _),mul_comm _ (1-(m:ℝ))]
  exact he

lemma fill_expense (hg : Measurable g)
    (hd : ∀ᵐ z:I, T'<z → D g j z ≤ 1-(t:ℝ)) (i : I) :
    (∫ z in filled g T' i j, D g j z) - (∫ z in outSet g i j, D g j z) ≤
      (volume.real (filled g T' i j)-D g i j)*(1-(t:ℝ)) := by
  have sub : outSet g i j ⊆ filled g T' i j := subset_union_left
  have hm := out_meas hg i j
  rw [← setIntegral_sdiff hm (d_int hg j).integrableOn sub]
  have he : (∫ z in filled g T' i j \ outSet g i j, D g j z) ≤
      ∫ _ in filled g T' i j \ outSet g i j, 1-(t:ℝ) :=
    setIntegral_mono_on_ae (d_int hg j).integrableOn (integrable_const _)
      (((out_meas hg i j).union measurableSet_Ioi).diff hm)
      (hd.mono fun _ hz h => hz (h.1.resolve_left h.2))
  rw [setIntegral_const,smul_eq_mul,measureReal_sdiff sub hm] at he
  exact he

lemma fill_cost_of {ε δ : ℝ} (hε : 0≤ε) (hδ : 0≤δ) (hg : Measurable g) (hw : w ≤ m)
    (hi : ∀ᵐ x:I, (m<x → g (x,i,j) = true) ∧ (g (x,i,j) = true → q<x))
    (hn : ∀ᵐ x:I, q<x → x<w → 1-(q:ℝ)-ε ≤ N g x i)
    (ho : ∀ᵐ z:I, g (i,j,z) = true → t<z)
    (hd : ∀ᵐ z:I, T'<z → D g j z ≤ 1-(t:ℝ)) (ht : (T':ℝ) = (t:ℝ)+δ)
    (hp : pay g i j (Ioi m) (filled g T' i j) ≤ pay g i j (inc g i j) (outSet g i j)) :
    (1-(q:ℝ)-t-ε-δ)*(N g i j-(1-(m:ℝ))) ≤
      max (N g i j-t) 0*(1-(t:ℝ)-D g i j) + ((m:ℝ)-w) := by
  let v := volume.real (filled g T' i j)
  have he : D g i j ≤ v := measureReal_mono (μ:=volume)
    (show outSet g i j ⊆ filled g T' i j from subset_union_left)
  have hv : v ≤ 1-(t:ℝ) := by
    have hr : t≤T' := show (t:ℝ)≤T' from by linarith only [ht,hδ]
    rw [← length t]
    apply len_ae
    filter_upwards [ho] with z hz h
    exact Or.elim h hz (fun h => hr.trans_lt h)
  have hv' : 1-(T':ℝ) ≤ v := by
    rw [← length]
    exact measureReal_mono (show Ioi T' ⊆ filled g T' i j from subset_union_right)
  have hi' : 1-(m:ℝ) ≤ N g i j := by
    rw [← length]
    exact len_ae (show Ioi m ≤ᵐ[volume] inc g i j from hi.mono fun _ hx => hx.1)
  have e := mul_le_mul (le_max_left (N g i j-t) 0) (sub_le_sub_right hv (D g i j))
    (sub_nonneg.mpr he) (le_max_right _ _)
  have hn' := mul_le_mul_of_nonneg_right
    (show 1-(t:ℝ)-δ ≤ v by linarith only [hv',ht]) (sub_nonneg.mpr hi')
  have h₁ := fill_income hε hg hw hi hn
  have h₂ := fill_expense hg hd i
  rw [pay,pay,length] at hp
  change 1-(m:ℝ)+v-(1-(m:ℝ))*v- (∫ x in Ioi m, N g x i) - (∫ z in filled g T' i j, D g j z)
    ≤ N g i j + D g i j - N g i j * D g i j - (∫ x in inc g i j, N g x i) -
      (∫ z in outSet g i j, D g j z) at hp
  unfold v at *
  linarith only [h₁,h₂,hp,e,hn']

lemma fill_cost (hg : Measurable g) (hw : w ≤ m)
    (hi : ∀ᵐ x:I, (m<x → g (x,i,j) = true) ∧ (g (x,i,j) = true → q<x))
    (hn : ∀ᵐ x:I, q<x → x<w → 1-(q:ℝ)-0.008 ≤ N g x i)
    (ho : ∀ᵐ z:I, g (i,j,z) = true → t<z)
    (hd : ∀ᵐ z:I, T'<z → D g j z ≤ 1-(t:ℝ)) (ht : (T':ℝ) = (t:ℝ)+0.008)
    (hp : pay g i j (Ioi m) (filled g T' i j) ≤ pay g i j (inc g i j) (outSet g i j)) :
    (1-(q:ℝ)-t-0.016)*(N g i j-(1-(m:ℝ))) ≤
      max (N g i j-t) 0*(1-(t:ℝ)-D g i j) + ((m:ℝ)-w) := by
  have he := fill_cost_of (show (0:ℝ)≤0.008 by norm_num) (show (0:ℝ)≤0.008 by norm_num)
    hg hw hi hn ho hd ht hp
  linarith only [he]

private lemma margin {N t l u D r v : ℝ} (a : Frame (t-l) u D r v)
    (hn : l≤N) (hs : N≤t+u) :
    max (N-t) 0 * (u+D) ≤ (u-0.017)*(N-l) := by
  rcases le_total N t with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),zero_mul]
    exact mul_nonneg (by linarith only [a.ul]) (sub_nonneg.mpr hn)
  rw [max_eq_left (sub_nonneg.mpr h)]
  have he : 0 ≤ (u-0.017)*(t-l) - (D+0.017)*u := by
    linarith only [mul_nonneg (sub_nonneg.mpr a.al.le) (show 0≤u-0.017 by linarith only [a.ul]),
      mul_le_mul_of_nonneg_right a.dh.le a.up.le,a.ul]
  linarith only [he,mul_le_mul_of_nonneg_left hs (show 0≤D+0.017 by linarith only [a.dp])]

lemma low_degree {N t l u D r v w d : ℝ} (a : Frame (t-l) u D r v)
    (hn : l≤N) (hs : N≤t+u) (he : 1-2*t=u+D)
    (hw : w < 0.001*(N-l))
    (h : (u-0.016)*(N-l) ≤ max (N-t) 0*(1-t-d)+w) : d<t := by
  by_contra! h'
  have e := mul_le_mul_of_nonneg_left (show 1-t-d≤u+D by linarith only [he,h'])
    (le_max_right (N-t) 0)
  linarith only [e,h,hw,margin a hn hs]

#print axioms fill_cost_of
#print axioms fill_cost
#print axioms low_degree
end Colouring.Continuum.Strip

