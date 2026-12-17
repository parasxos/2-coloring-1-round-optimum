module

public import TreeSwapTable

@[expose] public section


/-! R13. Realize arbitrary valid test tables by disjoint measurable
replacements of a single type. -/
open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large Hessian
open Collapse (Bounded)
variable {g : Rule} {l w : I} {T : Plan} {A B:Tables}

def tl (g : Rule) (l : I) (T:Plan) (A:Tables) : Stripe.Table :=
  (J g l ×ˢ J g l).piecewise (fun z => 1-T.L z)
    ((J g l ×ˢ Strip.band g).piecewise (fun z => T.X z.1)
    ((Strip.band g ×ˢ Strip.band g).piecewise (fun _ => T.b) A.L))
def tr (g : Rule) (l w : I) (T:Plan) (A:Tables) : Stripe.Table :=
  (J g l ×ˢ J g l).piecewise (fun z => 1-T.R z)
    (((J g l ∪ E₁ l w) ×ˢ E₁ l w).piecewise (fun _ => 0) A.R)
def tc (g : Rule) (l w : I) (T:Plan) (A:Tables) : Stripe.Table :=
  (J g l ×ˢ J g l).piecewise (fun z => 1-T.C z)
    ((J g l ×ˢ Strip.band g).piecewise (fun z => T.Y z.1)
    ((E₁ l w ×ˢ (J g l ∪ Strip.band g)).piecewise (fun _ => 1) A.C))

lemma splice {S : Set Pair} [DecidablePred (· ∈ S)] {L R : Stripe.Table}
    (hs : MeasurableSet S) (hl : Stripe.Bit L) (hr : Stripe.Bit R) :
    Stripe.Bit (S.piecewise L R) := by
  have he (v:Pair) : S.piecewise L R v=0 ∨ S.piecewise L R v=1 := by
    by_cases h : v∈S
    · simpa only [piecewise_eq_of_mem _ _ _ h] using hl.bit v
    simpa only [piecewise_eq_of_notMem _ _ _ h] using hr.bit v
  refine ⟨Bounded.unit (hl.bd.meas.piecewise hs hr.bd.meas) ?_,he⟩
  intro v
  rcases he v with h|h <;> simp [h]

def build (h : Valid g l T) (A:Tables) (w:I) : Tables :=
  ⟨tl g l T A,tc g l w T A,tr g l w T A,
    splice (S:=J g l ×ˢ J g l) (measurableSet_Ioo.prod measurableSet_Ioo) (flip_bit h.left)
      (splice (S:=J g l ×ˢ Strip.band g) (measurableSet_Ioo.prod measurableSet_Ioo) ⟨h.xi.comp measurable_fst,fun v => h.xb v.1⟩
      (splice (S:=Strip.band g ×ˢ Strip.band g) (measurableSet_Ioo.prod measurableSet_Ioo) ⟨Bounded.const _,fun _ => h.bit⟩ A.left)),
    splice (S:=J g l ×ˢ J g l) (measurableSet_Ioo.prod measurableSet_Ioo) (flip_bit h.center)
      (splice (S:=J g l ×ˢ Strip.band g) (measurableSet_Ioo.prod measurableSet_Ioo) ⟨h.yi.comp measurable_fst,fun v => h.yb v.1⟩
      (splice (S:=E₁ l w ×ˢ (J g l ∪ Strip.band g)) (measurableSet_Ioo.prod (measurableSet_Ioo.union measurableSet_Ioo))
        ⟨Bounded.const _,fun _ => .inr rfl⟩ A.center)),
    splice (S:=J g l ×ˢ J g l) (measurableSet_Ioo.prod measurableSet_Ioo) (flip_bit h.right)
      (splice (S:=(J g l ∪ E₁ l w) ×ˢ E₁ l w) ((measurableSet_Ioo.union measurableSet_Ioo).prod measurableSet_Ioo)
        ⟨Bounded.const _,fun _ => .inl rfl⟩ A.right)⟩

lemma changes (hg : Selected g) (hq : lowerCut g < σ l) {v : Pair} (hv : Basis g l w A v)
    (hL : B.L v = tl g l T A v) (hC : B.C v = tc g l w T A v) (hR : B.R v = tr g l w T A v) :
    Change g l w T A B v := by
  have ht := hg.orient
  have hlt (h : v∈J g l ×ˢ J g l) : v∉J g l ×ˢ Strip.band g := fun e => e.2.2.not_gt h.2.1
  have hti (h : v∈J g l ×ˢ J g l) : v∉Strip.band g ×ˢ Strip.band g := fun e => e.1.2.not_gt h.1.1
  have hrc (h : v∈J g l ×ˢ J g l) : v∉(J g l ∪ E₁ l w) ×ˢ E₁ l w := fun e => e.2.1.not_gt h.2.2
  have hcc (h : v∈J g l ×ˢ J g l) : v∉E₁ l w ×ˢ (J g l ∪ Strip.band g) := fun e => e.1.1.not_gt h.1.2
  have hc (h : v∈J g l ×ˢ Strip.band g) : v∉E₁ l w ×ˢ (J g l ∪ Strip.band g) := fun e => e.1.1.not_gt h.1.2
  have hz (h : v∈J g l ×ˢ Strip.band g) : v∉Strip.band g ×ˢ Strip.band g := fun e => e.1.2.not_gt h.1.1
  have hm (h : v.1∈J g l ∪ E₁ l w) (h' : v.2∈J g l ∪ Strip.band g) : A.C v=0 := by
    exact (A.center.bit v).resolve_right (fun e => h'.elim
      (fun k => k.2.not_gt ((hv.row h).mp e)) (fun k => (k.2.trans hq).not_gt ((hv.row h).mp e)))
  refine ⟨?_,?_,?_⟩
  · rw [hL,tl]
    by_cases h : v∈J g l ×ˢ J g l
    · rw [piecewise_eq_of_mem _ _ _ h,indicator_of_mem h,indicator_of_notMem (hlt h),
        indicator_of_notMem (hti h),(hv.L (.inl h.1)).mpr (ht.trans_lt h.2.1)]
      ring
    rw [piecewise_eq_of_notMem _ _ _ h,indicator_of_notMem h]
    by_cases h : v∈J g l ×ˢ Strip.band g
    · rw [piecewise_eq_of_mem _ _ _ h,indicator_of_mem h,indicator_of_notMem (hz h),
        (hv.L (.inl h.1)).mpr h.2.1]
      ring
    rw [piecewise_eq_of_notMem _ _ _ h,indicator_of_notMem h]
    by_cases h : v∈Strip.band g ×ˢ Strip.band g
    · rw [piecewise_eq_of_mem _ _ _ h,indicator_of_mem h,(hv.L (.inr h.1)).mpr h.2.1]
      ring
    rw [piecewise_eq_of_notMem _ _ _ h,indicator_of_notMem h]
    ring
  · rw [hR,tr]
    by_cases h : v∈J g l ×ˢ J g l
    · rw [piecewise_eq_of_mem _ _ _ h,indicator_of_mem h,indicator_of_notMem (hrc h),
        (hv.R (.inl h.2)).mpr h.1.1]
      ring
    rw [piecewise_eq_of_notMem _ _ _ h,indicator_of_notMem h]
    by_cases h : v∈(J g l ∪ E₁ l w) ×ˢ E₁ l w
    · rw [piecewise_eq_of_mem _ _ _ h,indicator_of_mem h,
        (hv.R (.inr h.2)).mpr (h.1.elim And.left fun he => hq.trans he.1)]
      ring
    rw [piecewise_eq_of_notMem _ _ _ h,indicator_of_notMem h]
    ring
  rw [hC,tc]
  by_cases h : v∈J g l ×ˢ J g l
  · rw [piecewise_eq_of_mem _ _ _ h,indicator_of_mem h,indicator_of_notMem (hlt h),
      indicator_of_notMem (hcc h),hm (.inl h.1) (.inl h.2)]
    ring
  rw [piecewise_eq_of_notMem _ _ _ h,indicator_of_notMem h]
  by_cases h : v∈J g l ×ˢ Strip.band g
  · rw [piecewise_eq_of_mem _ _ _ h,indicator_of_mem h,indicator_of_notMem (hc h),
      hm (.inl h.1) (.inr h.2)]
    ring
  rw [piecewise_eq_of_notMem _ _ _ h,indicator_of_notMem h]
  by_cases h : v∈E₁ l w ×ˢ (J g l ∪ Strip.band g)
  · rw [piecewise_eq_of_mem _ _ _ h,indicator_of_mem h,hm (.inr h.1) h.2]
    ring
  rw [piecewise_eq_of_notMem _ _ _ h,indicator_of_notMem h]
  ring

#print axioms changes
end Colouring.Continuum.Residual.Arms.Swap
