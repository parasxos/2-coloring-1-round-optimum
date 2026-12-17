module

public import TreeSwapScalar

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large Hessian
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l w : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n) (d : Regime g h l)
variable {A B:Tables} {T:Plan}

private lemma rank {F : I → ℝ} {a:I} (h : ∀ i,F i=0 ∨ F i=1)
    (hh : ∀ᵐ i:I,F i=1 ↔ a < i) : (∫ i,F i)=1-(a:ℝ) := by
  rw [← ResetData.length,← integral_indicator_one measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [hh] with i hi
  by_cases he : a < i
  · rw [indicator_of_mem (show i∈Ioi a from he),Pi.one_apply,hi.mpr he]
  rw [indicator_of_notMem (show i∉Ioi a from he)]
  exact (h i).resolve_right (mt hi.mp he)

abbrev xL (g:Rule) (l:I) (T:Plan) := Strip.row (lowerCut g) (σ l) T.L
abbrev xR (g:Rule) (l:I) (T:Plan) := Strip.col (lowerCut g) (σ l) T.R

lemma c_col (ha:∀ᵐ v:Pair,Basis g l w A v) :
    ∀ᵐ i:I,i∈J g l ∪ Strip.band g → Stripe.col A.C i=1-(w:ℝ) := by
  filter_upwards [ae_rev ha] with i hi hv
  exact rank (fun z => A.center.bit (z,i)) (hi.mono fun _ hz => hz.col hv)

lemma c_row (ha:∀ᵐ v:Pair,Basis g l w A v) :
    ∀ᵐ i:I,i∈J g l ∪ E₁ l w → Stripe.row A.C i=(l:ℝ) := by
  filter_upwards [ae_fwd ha] with i hi hv
  rw [show (l:ℝ)=1-(σ l:ℝ) by rw [unitInterval.coe_symm_eq,sub_sub_cancel]]
  exact rank (fun z => A.center.bit (i,z)) (hi.mono fun _ hz => hz.row hv)

lemma b_row (hg:Selected g) (ht:Valid g l T)
    (ha:∀ᵐ v:Pair,Basis g l w A v) (hb:∀ᵐ v:Pair,Change g l w T A B v) :
    ∀ᵐ i:I,(i∈J g l → Stripe.row B.L i=1-q g-xL g l T i+Large.gap g*T.X i) ∧
      (i∈Strip.band g → Stripe.row B.L i=1-q g+Large.gap g*T.b) := by
  filter_upwards [ae_fwd ha,ae_fwd hb] with i hi hv
  have he (h : i∈J g l ∪ Strip.band g) : (∫ z, A.L (i,z))=1-t g :=
    rank (a:=small g) (fun z => A.left.bit (i,z)) (hi.mono fun _ hz => hz.L h)
  have ih := (B.left.bd.comp (show Measurable (fun z => (i,z)) by fun_prop)).int
  have ia := (A.left.bd.comp (show Measurable (fun z => (i,z)) by fun_prop)).int
  have it := (ht.left.bd.comp (show Measurable (fun z => (i,z)) by fun_prop)).int
  constructor
  · intro hm
    have hm' : i∉Strip.band g := fun h => h.2.not_gt hm.1
    have h₁ : (∫ z,B.L (i,z) - A.L (i,z)) =
        ∫ z,(J g l).indicator (fun z => -T.L (i,z)) z+
          (Strip.band g).indicator (fun _ => T.X i-1) z := by
      apply integral_congr_ae
      filter_upwards [hv] with z hz
      rw [hz.L]
      simp only [indicator,mem_prod,hm,hm',true_and,false_and,ite_false,add_zero]
    erw [integral_sub ih ia,he (.inl hm),
      integral_add (it.neg.indicator measurableSet_Ioo) ((integrable_const _).indicator measurableSet_Ioo),
      integral_indicator measurableSet_Ioo,integral_indicator measurableSet_Ioo,integral_neg,
      setIntegral_const,smul_eq_mul,band_mass hg] at h₁
    change Stripe.row B.L i-(1-t g)= -xL g l T i+Large.gap g*(T.X i-1) at h₁
    unfold Large.gap at *
    linarith only [h₁]
  intro hm
  have hm' : i∉J g l := fun h => h.1.not_gt hm.2
  have h₁ : (∫ z,B.L (i,z)-A.L (i,z)) =
      ∫ z,(Strip.band g).indicator (fun _ => T.b-1) z := by
    apply integral_congr_ae
    filter_upwards [hv] with z hz
    rw [hz.L]
    simp only [indicator,mem_prod,hm,hm',true_and,false_and,ite_false,zero_add]
  rw [integral_sub ih ia,he (.inr hm),integral_indicator measurableSet_Ioo,setIntegral_const,
    smul_eq_mul,band_mass hg] at h₁
  change Stripe.row B.L i-(1-t g)= Large.gap g*(T.b-1) at h₁
  unfold Large.gap at *
  linarith only [h₁]

lemma b_col (hq:lowerCut g<σ l) (hw:σ l<w)
    (ha:∀ᵐ v:Pair,Basis g l w A v) (hb:∀ᵐ v:Pair,Change g l w T A B v) :
    ∀ᵐ i:I,(i∈J g l → Stripe.col B.R i=1-q g-xR g l T i) ∧
      (i∈E₁ l w → Stripe.col B.R i=1-(w:ℝ)) := by
  filter_upwards [ae_rev ha,ae_rev hb] with i hi hv
  have he (h : i∈J g l ∪ E₁ l w) : (∫ z, A.R (z,i))=1-q g :=
    rank (a:=lowerCut g) (fun z => A.right.bit (z,i)) (hi.mono fun _ hz => hz.R h)
  have ih := (B.right.bd.comp (show Measurable (fun z => (z,i)) by fun_prop)).int
  have ia := (A.right.bd.comp (show Measurable (fun z => (z,i)) by fun_prop)).int
  constructor
  · intro hm
    have hm' : i∉E₁ l w := fun h => h.1.not_gt hm.2
    have h₁ : (∫ z,B.R (z,i)-A.R (z,i)) =
        ∫ z,(J g l).indicator (fun z => -T.R (z,i)) z := by
      apply integral_congr_ae
      filter_upwards [hv] with z hz
      rw [hz.R]
      simp only [indicator,mem_prod,hm,hm',and_true,and_false,ite_false,add_zero]
    rw [integral_sub ih ia,he (.inl hm),integral_indicator measurableSet_Ioo,integral_neg] at h₁
    change Stripe.col B.R i-(1-q g)= -xR g l T i at h₁
    linarith only [h₁]
  intro hm
  have hm' : i∉J g l := fun h => h.2.not_gt hm.1
  have h₁ : (∫ z,B.R (z,i)-A.R (z,i)) =
      ∫ z,(J g l ∪ E₁ l w).indicator (fun _ => (-1:ℝ)) z := by
    apply integral_congr_ae
    filter_upwards [hv] with z hz
    rw [hz.R]
    simp only [indicator,mem_prod,hm,hm',and_true,and_false,ite_false,zero_add]
  have hd : Disjoint (J g l) (E₁ l w) := disjoint_left.mpr fun _ h h' => h.2.not_gt h'.1
  rw [integral_sub ih ia,he (.inr hm),integral_indicator (measurableSet_Ioo.union measurableSet_Ioo),
    setIntegral_const,smul_eq_mul,measureReal_union hd measurableSet_Ioo,
    massIoo hq.le,massIoo hw.le] at h₁
  unfold Stripe.col q at *
  linarith only [h₁]

#print axioms b_row
#print axioms b_col
end Colouring.Continuum.Residual.Arms.Swap
