module

public import TreeSwapMasks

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

def atom (g h:Rule) (l:I) (T:Plan) (v:Pair) :=
    T.L v*(price g-missingOut g h l v) +
    T.C v*(price g-xR g l T v.1-xL g l T v.2) +
    T.R v*(price g-missingIn g h l v)

lemma atom_bd (hh:Measurable h) (ht:Valid g l T) : Bounded (atom g h l T) :=
  ((ht.left.bd.mul ((Bounded.const _).sub (mo_bd g l hh))).add
    (ht.center.bd.mul (((Bounded.const _).sub
      ((col_bd ht.right.bd _ _).comp measurable_fst)).sub
        ((row_bd ht.left.bd _ _).comp measurable_snd)))).add
    (ht.right.bd.mul ((Bounded.const _).sub (mi_bd g l hh)))

lemma fst_int {S U:Set I} (F:I→ℝ) :
    (∫ v:Pair in S ×ˢ U,F v.1)=volume.real U*(∫ i in S,F i) := by
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,integral_fun_fst,smul_eq_mul,measureReal_restrict_apply_univ]

lemma snd_int {S U:Set I} (F:I→ℝ) :
    (∫ v:Pair in S ×ˢ U,F v.2)=volume.real S*(∫ i in U,F i) := by
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,integral_fun_snd,smul_eq_mul,measureReal_restrict_apply_univ]

lemma plan_row (ht:Valid g l T) :
    (∫ i in J g l,xL g l T i)=(∫ v in J g l ×ˢ J g l,T.L v) := by
  erw [Measure.volume_eq_prod (α:=I) (β:=I),setIntegral_prod _ ht.left.bd.int.integrableOn]
  rfl

lemma plan_col (ht:Valid g l T) :
    (∫ i in J g l,xR g l T i)=(∫ v in J g l ×ˢ J g l,T.R v) := by
  erw [Measure.volume_eq_prod (α:=I) (β:=I),← Measure.prod_restrict,
    integral_prod_symm _ (by rw [Measure.prod_restrict];exact ht.right.bd.int.integrableOn)]
  rfl

lemma size_eq (g:Rule) (l:I) : Strip.L g l=cRank g l+price g := by
  rw [cRank,Mark.height_gap,Strip.L,unitInterval.coe_symm_eq,price,u,Large.gap]
  ring

lemma one_price (g:Rule) : price g=1-2*q g := by unfold price u Large.gap;ring

include a b c d
set_option maxHeartbeats 650000 in
lemma core_atom (hw:(w:ℝ)=1-(l:ℝ)+bCut f) (hw':σ l<w) (ht:Valid g l T)
    (ha:∀ᵐ v:Pair,Basis g l w A v) (hb:∀ᵐ v:Pair,Change g l w T A B v) :
    ∀ᵐ v:Pair,v∈J g l ×ˢ J g l →
      core h A B T v = atom g h l T v+Mark.outX g h v-price g+
        (xL g l T v.2-Strip.L g l*T.L v)+(xR g l T v.1-Strip.L g l*T.R v)-bCut f*T.L v := by
  have hr := b_row a.term.sel ht ha hb
  have hc := b_col (child_gap a c.blocks).1 hw' ha hb
  filter_upwards [inner_degrees a b c d,A_mass a b c d,ht.touches,
    measurePreserving_fst.quasiMeasurePreserving.ae (c_col ha),
    measurePreserving_snd.quasiMeasurePreserving.ae (c_row ha),
    measurePreserving_fst.quasiMeasurePreserving.ae hc,
    measurePreserving_snd.quasiMeasurePreserving.ae hr] with v hd hu hh h₁ h₂ h₃ h₄ hv
  obtain ⟨hl,hc,_⟩ := hh hv.1 hv.2
  have hL : T.L v*Mark.outX g h v=Mark.outX g h v := by
    by_cases h : inDeg g v≤l
    · rw [hl h,one_mul]
    rw [hu hv.1 hv.2,incomingTrace,indicator_of_notMem (show v∉{v|inDeg g v≤l} from h),mul_zero,mul_zero]
  have hC : T.C v*T.X v.2=T.X v.2 := by
    by_cases h : T.X v.2=0
    · rw [h,mul_zero]
    rw [hc h,one_mul]
  rw [core,atom,lCost,rCost,cCost,h₁ (.inl hv.1),h₂ (.inl hv.2),
    h₃.1 hv.1,h₄.1 hv.2,(hd hv.1 hv.2).1,(hd hv.1 hv.2).2,hw,Strip.L,
    unitInterval.coe_symm_eq,one_price]
  linear_combination hL + Large.gap g*hC

set_option maxHeartbeats 650000 in
lemma core_sum (hw:(w:ℝ)=1-(l:ℝ)+bCut f) (hw':σ l<w) (ht:Valid g l T)
    (ha:∀ᵐ v:Pair,Basis g l w A v) (hb:∀ᵐ v:Pair,Change g l w T A B v) :
    (∫ v in J g l ×ˢ J g l, core h A B T v) = payoff g h l T+Large.gap g*U g l-
      price g*(Strip.L g l)^2-bCut f*(∫ v in J g l ×ˢ J g l,T.L v) := by
  have he := core_atom a b c d hw hw' ht ha hb
  have hℓ : volume.real (J g l)=Strip.L g l := massIoo (child_gap a c.blocks).1.le
  have ia := atom_bd c.blocks.meas ht
  have io := Mark.outX_bd g c.blocks.meas
  have ic : Bounded (fun v:Pair => xR g l T v.1) :=
    (col_bd ht.right.bd _ _).comp measurable_fst
  have ir : Bounded (fun v:Pair => xL g l T v.2) :=
    (row_bd ht.left.bd _ _).comp measurable_snd
  have ip := (ia.add io).sub (Bounded.const (price g))
  have il := (Bounded.const (Strip.L g l)).mul ht.left.bd
  have it := (Bounded.const (Strip.L g l)).mul ht.right.bd
  have ib := (Bounded.const (bCut f)).mul ht.left.bd
  have h₁ := ir.sub il
  have h₂ := ic.sub it
  rw [setIntegral_congr_ae (measurableSet_Ioo.prod measurableSet_Ioo) he,
    integral_sub ((ip.add h₁).add h₂).int.integrableOn ib.int.integrableOn,
    integral_add (ip.add h₁).int.integrableOn h₂.int.integrableOn,
    integral_add ip.int.integrableOn h₁.int.integrableOn,
    integral_sub (ia.add io).int.integrableOn (integrable_const _),
    integral_add ia.int.integrableOn io.int.integrableOn,
    integral_sub ir.int.integrableOn il.int.integrableOn,
    integral_sub ic.int.integrableOn it.int.integrableOn,
    setIntegral_const,smul_eq_mul,Tree.vprod,A_integral a b c d,snd_int (xL g l T),
    fst_int (xR g l T),plan_row ht,plan_col ht,hℓ]
  simp only [integral_const_mul,show (∫ v in J g l ×ˢ J g l,atom g h l T v)=payoff g h l T from rfl]
  ring

#print axioms core_sum
end Colouring.Continuum.Residual.Arms.Swap
