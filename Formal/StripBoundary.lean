module

public import StripScore
public import StrictShellPrice

@[expose] public section


/-! A07. At a marker immediately below the existing prefix, place a
new singleton class. The three reset regions are specified separately. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
open Collapse (Bounded bbits)
variable {f g h : Rule} {e X s m l i y z : I} {p : Blocks}

abbrev zone (g : Rule) (l : I) := J g l ∪ band g
lemma jm (g : Rule) (l : I) : MeasurableSet (J g l) := measurableSet_Ioo
lemma bm (g : Rule) : MeasurableSet (band g) := measurableSet_Ioo
lemma zm (g : Rule) (l : I) : MeasurableSet (zone g l) := (jm g l).union (bm g)
lemma jb (g : Rule) (l : I) : Disjoint (J g l) (band g) :=
  disjoint_left.mpr fun _ hx hy => hx.1.not_gt hy.2

namespace Marker
variable (a : Marker)
open Classical in
def setTo (S : Set Pair) (r : ℝ) (v : Stripe.Table) := S.piecewise (fun _ => r) v

lemma put {S : Set Pair} {r : ℝ} {v : Stripe.Table} {x : Pair} (hx : x ∈ S) :
    setTo S r v x = r := by classical rw [setTo,piecewise_eq_of_mem _ _ _ hx]
lemma keep {S : Set Pair} {r : ℝ} {v : Stripe.Table} {x : Pair} (hx : x ∉ S) :
    setTo S r v x = v x := by classical rw [setTo,piecewise_eq_of_notMem _ _ _ hx]

def single (a : Marker) (g : Rule) (l : I) : Marker where
  left := setTo (zone g l ×ˢ zone g l) 1 a.left
  center := setTo (J g l ×ˢ zone g l) 0 a.center
  right := setTo (J g l ×ˢ J g l) 1 a.right
  bl := Stripe.choose_bit a.bl ((zm g l).prod (zm g l)) (Or.inr rfl)
  bc := Stripe.choose_bit a.bc ((jm g l).prod (zm g l)) (Or.inl rfl)
  br := Stripe.choose_bit a.br ((jm g l).prod (jm g l)) (Or.inr rfl)

def rCost (a : Marker) (h : Rule) (v : Pair) :=
  a.K₀ v*(N h v.1 v.2+Stripe.row a.center v.2-1)
def cCost (a : Marker) (g : Rule) (l : I) (v : Pair) :=
  a.center v*(1-Stripe.col (a.single g l).right v.1-Stripe.row a.left v.2)
def lCost (a : Marker) (g h : Rule) (l : I) (v : Pair) :=
  a.I₀ v*(D h v.1 v.2+Stripe.col (a.single g l).center v.1-1)

lemma rb (hh : Measurable h) : Bounded (a.rCost h) :=
  a.Kb.mul (((N_bd hh).add ((Stripe.row_bd a.bc).comp measurable_snd)).sub Bounded.one)
lemma cb (g : Rule) (l : I) : Bounded (a.cCost g l) :=
  a.bc.bd.mul ((Bounded.one.sub ((Stripe.col_bd (a.single g l).br).comp measurable_fst)).sub
    ((Stripe.row_bd a.bl).comp measurable_snd))
lemma lb (hh : Measurable h) (g : Rule) (l : I) : Bounded (a.lCost g h l) :=
  a.Ib.mul (((D_bd hh).add ((Stripe.col_bd (a.single g l).bc).comp measurable_fst)).sub Bounded.one)

lemma diff (hh : Measurable h) (g : Rule) (l : I) :
    a.value h-(a.single g l).value h =
    (∫ v in J g l ×ˢ J g l, a.rCost h v)+
    (∫ v in J g l ×ˢ zone g l, a.cCost g l v)+
    (∫ v in zone g l ×ˢ zone g l, a.lCost g h l v) := by
  let d := a.single g l
  have hr := a.right_change hh d.br
  have hc := a.center_change (h:=h) d.br d.bc
  have hl := Stripe.gain_eq hh a.bl d.bl d.bc d.right
  have er : (∫ v in J g l ×ˢ J g l, a.rCost h v) =
      a.value h - Stripe.score h a.left a.center d.right := by
    rw [hr,← integral_indicator ((jm g l).prod (jm g l))]
    apply integral_congr_ae
    filter_upwards with v
    by_cases hv : v ∈ J g l ×ˢ J g l
    · simp only [indicator_of_mem hv,d,single,put hv,rCost,K₀]
    simp only [indicator_of_notMem hv,d,single,keep hv,sub_self,zero_mul]
  have ec : (∫ v in J g l ×ˢ zone g l, a.cCost g l v) =
      Stripe.score h a.left a.center d.right - Stripe.score h a.left d.center d.right := by
    rw [hc,← integral_indicator ((jm g l).prod (zm g l))]
    apply integral_congr_ae
    filter_upwards with v
    by_cases hv : v ∈ J g l ×ˢ zone g l
    · simp only [indicator_of_mem hv,d,single,put hv,cCost,sub_zero]
    simp only [indicator_of_notMem hv,d,single,keep hv,sub_self,zero_mul]
  have el : (∫ v in zone g l ×ˢ zone g l, a.lCost g h l v) =
      -(d.value h - Stripe.score h a.left d.center d.right) := by
    rw [value,hl,← integral_indicator ((zm g l).prod (zm g l)),← integral_neg]
    apply integral_congr_ae
    filter_upwards with v
    by_cases hv : v ∈ zone g l ×ˢ zone g l
    · simp only [indicator_of_mem hv,d,single,put hv,lCost,I₀]
      ring
    simp only [indicator_of_notMem hv,d,single,keep hv,sub_self,zero_mul,neg_zero]
  rw [er,ec,el]
  change a.value h-d.value h = _
  ring

#print axioms diff
end Marker
end Colouring.Continuum.Strip
