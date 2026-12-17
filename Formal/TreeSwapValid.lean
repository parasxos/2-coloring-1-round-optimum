module

public import TreeSwapData

@[expose] public section


/-! R13. Both ordinary clones and the new exchange rank are feasible
marked policies, with the appropriate forced interface contacts. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large Hessian
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n) (d : Regime g h l)

lemma before {P:T→Prop} (hp:∀ᵐ v:T,P v) : ∀ᵐ x:I,∀ᵐ v:Pair,P (x,v.1,v.2) := by
  rw [Measure.volume_eq_prod] at hp
  exact Measure.ae_ae_of_ae_prod hp

lemma amidst {P:T→Prop} (hp:∀ᵐ v:T,P v) : ∀ᵐ x:I,∀ᵐ v:Pair,P (v.1,x,v.2) := by
  have mp : MeasurePreserving (fun v:T => (v.2.1,v.1,v.2.2)) volume volume :=
    volume_preserving_prodAssoc.comp ((Measure.measurePreserving_swap.prod
      (MeasurePreserving.id volume)).comp PairStep.outward_mp.symm)
  exact before (P:=fun v => P (v.2.1,v.1,v.2.2)) (mp.quasiMeasurePreserving.ae hp)

lemma after {P:T→Prop} (hp:∀ᵐ v:T,P v) : ∀ᵐ x:I,∀ᵐ v:Pair,P (v.1,v.2,x) := by
  have mp : MeasurePreserving (fun v:T => (v.2.1,v.2.2,v.1)) volume volume :=
    volume_preserving_prodAssoc.comp Measure.measurePreserving_swap
  exact before (P:=fun v => P (v.2.1,v.2.2,v.1)) (mp.quasiMeasurePreserving.ae hp)

lemma flip_bit {A : Stripe.Table} (h : Stripe.Bit A) : Stripe.Bit (fun v => 1-A v) := by
  refine ⟨(Bounded.const _).sub h.bd,fun v => ?_⟩
  rcases h.bit v with e|e <;> simp [e]

lemma binary {α:Type} (S : Set α) (x:α) :
    S.indicator (1:α→ℝ) x=0 ∨ S.indicator (1:α→ℝ) x=1 := by
  by_cases h : x∈S <;> simp [h]

include a b c d
theorem citizens : ∀ᵐ x:I,x∈J g l → Valid g l (citizen g h l x) := by
  have hr := in_region a b c d
  filter_upwards [before c.blocks.residual,amidst c.blocks.residual,after c.blocks.residual,
    ae_fwd hr,ae_rev hr] with x hl hc hw hi hy hx
  have hm := incoming_bd a.flat.meas l
  exact ⟨flip_bit (Stripe.left_bit c.blocks.meas x),
    flip_bit (Stripe.center_bit c.blocks.meas x),flip_bit (Stripe.right_bit c.blocks.meas x),
    hm.comp (measurable_const.prodMk measurable_id),hm.comp (measurable_id.prodMk measurable_const),
    fun i => binary _ (x,i),fun i => binary _ (i,x),binary _ _,by
      filter_upwards [hl,hc,hw] with v hl hc hw hu hv
      have hb (z i j:I) (hz:z∈J g l) (hi:i∈J g l) (hj:j∈J g l)
          (he:h (z,i,j)=g (z,i,j)) (ht:inDeg g (i,j)≤l) : 1-W h z i j=1 := by
        rw [W_false (show h (z,i,j)≠true from fun h =>
          cut_high (flipOuter_alt a.flat.alt) (x:=j) (y:=i) ht hz.2 (he.symm.trans h)),sub_zero]
      have hp (i j:I) (ht:incomingTrace g l (i,j)≠0) : inDeg g (i,j)≤l :=
        by_contra fun h => ht (indicator_of_notMem (show (i,j)∉{v | inDeg g v≤l} from h) _)
      exact ⟨hb _ _ _ hx hu hv (hl hx.2 hu.2 hv.2),
        fun h => hb _ _ _ hu hx hv (hc hu.2 hx.2 hv.2) (hp _ _ h),
        fun h => hb _ _ _ hu hv hx (hw hu.2 hv.2 hx.2) (hp _ _ h)⟩,by
      filter_upwards [hi,hy] with y hi hy hv
      have hz (x y:I) (he:inDeg g (x,y)≤l → y∉leftSet g l) :
          incomingTrace g l (x,y)*bandBit g l y=0 := by
        by_cases h : inDeg g (x,y)≤l
        · rw [bandBit,indicator_of_notMem (he h),mul_zero]
        rw [incomingTrace,indicator_of_notMem (show (x,y)∉{v | inDeg g v≤l} from h),zero_mul]
      exact ⟨hz _ _ fun h => (hi hx hv h).2,hz _ _ fun h => (hy hv hx h).2⟩⟩

theorem visitor : Valid g l (guest g l) := by
  refine ⟨flip_bit ⟨outgoing_bd a.flat.meas _,binary _⟩,⟨Bounded.const 0,fun _ => .inl rfl⟩,
    flip_bit ⟨incoming_bd a.flat.meas _,binary _⟩,Bounded.const 0,Bounded.one.indicator (H_meas ..),
    fun _ => .inl rfl,binary _,.inl rfl,?_,Eventually.of_forall fun _ _ => ⟨zero_mul _,mul_zero _⟩⟩
  filter_upwards [V_zero a c,A_mass a b c d,in_region a b c d] with v hv ha hr hx hy
  refine ⟨fun h => ?_,fun h => (h rfl).elim,fun h => ?_⟩
  · have h' : ¬outDeg g v≤l := by
      intro h'
      have he := ha hx hy
      rw [hv hx hy h',incomingTrace,indicator_of_mem (show v∈{p | inDeg g p≤l} from h),
        Pi.one_apply,mul_one] at he
      exact (d_pos a c).ne he
    exact sub_eq_self.mpr (indicator_of_notMem (show v∉{v | outDeg g v≤l} from h') _)
  have he : ¬inDeg g v≤l := fun h' => h (indicator_of_notMem (hr hx hy h').2 _)
  exact sub_eq_self.mpr (indicator_of_notMem (show v∉{v | inDeg g v≤l} from he) _)

#print axioms citizens
#print axioms visitor
end Colouring.Continuum.Residual.Arms.Swap
