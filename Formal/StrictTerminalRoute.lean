module

public import StrictTerminalSwap

@[expose] public section


/-! P09. Selection of the permutation for each quadruple. The decisions
made on ordinary ranks depend only on ranks that stay fixed. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Terminal
variable {f : Rule} {m X : I}

def plan (f : Rule) (X m : I) (x : Sample) : Plan :=
  let i := x.1
  let j := x.2.1
  let a := x.2.2.1
  let b := x.2.2.2.1
  let c := x.2.2.2.2.1
  let d := x.2.2.2.2.2
  if m < i ∧ m < j then
    if m < b then
      if m < c then .middle else if m < a then .first else .two
    else if m < c then
      if m < d ∧ b < X then .last else .three
    else if m < a then
      if m < d ∧ (outDeg f (b,c):ℝ) < 1-(m:ℝ) then .four else .one
    else if m < d then .four else .stay
  else .stay

lemma plan_meas (hf : Measurable f) (X m : I) : Measurable (plan f X m) := by
  unfold plan
  dsimp only
  have hd : Measurable (fun x : Sample => (outDeg f (x.2.2.2.1,x.2.2.2.2.1):ℝ)) :=
    (outDeg_meas hf).subtype_val.comp (by fun_prop)
  refine Measurable.ite ((measurableSet_lt (α:=I) measurable_const measurable_fst).inter
    (measurableSet_lt (α:=I) measurable_const measurable_snd.fst)) ?_ measurable_const
  refine Measurable.ite (measurableSet_lt (α:=I) measurable_const (by fun_prop)) ?_ ?_
  · exact Measurable.ite (measurableSet_lt (α:=I) measurable_const (by fun_prop)) measurable_const
      (Measurable.ite (measurableSet_lt (α:=I) measurable_const (by fun_prop)) measurable_const measurable_const)
  refine Measurable.ite (measurableSet_lt (α:=I) measurable_const (by fun_prop)) ?_ ?_
  · exact Measurable.ite ((measurableSet_lt (α:=I) measurable_const (by fun_prop)).inter
      (measurableSet_lt (α:=I) (by fun_prop) measurable_const)) measurable_const measurable_const
  exact Measurable.ite (measurableSet_lt (α:=I) measurable_const (by fun_prop))
    (Measurable.ite ((measurableSet_lt (α:=I) measurable_const (by fun_prop)).inter
      (measurableSet_lt hd measurable_const)) measurable_const measurable_const)
    (Measurable.ite (measurableSet_lt (α:=I) measurable_const (by fun_prop)) measurable_const measurable_const)

lemma plan_stable (f : Rule) (X m : I) (x : Sample) :
    plan f X m (route (plan f X m) x) = plan f X m x := by
  rcases x with ⟨i,j,a,b,c,d⟩
  let y := (i,j,a,b,c,d)
  suffices ∀ r, plan f X m y = r → plan f X m (perm r y) = r by
    exact this _ rfl
  intro r h
  dsimp only [y,plan] at h
  split_ifs at h <;> subst r
  all_goals simp only [plan,perm,y]; grind

theorem plan_mp (hf : Measurable f) (X m : I) :
    MeasurePreserving (route (plan f X m)) volume volume :=
  route_mp (plan_meas hf X m) (plan_stable f X m)

/-- Independent labels replace every active adjacent pair by (j,i).
A single active occurrence uses i. -/
def clone (f : Rule) (m i j : I) (p : T) : Bool :=
  if m < i ∧ m < j then
    f (if m < p.1 then (if m < p.2.1 then j else i) else p.1,
       if m < p.2.1 then (if m < p.2.2 then j else i) else p.2.1,
       if m < p.2.2 then i else p.2.2)
  else f p

lemma clone_fun {Ω : Type} [MeasurableSpace Ω] {i j : Ω → I} {g : Ω → T}
    (hf : Measurable f) (hi : Measurable i) (hj : Measurable j) (hg : Measurable g) :
    Measurable (fun x => clone f m (i x) (j x) (g x)) := by
  have hm {u : Ω → I} (hu : Measurable u) : MeasurableSet {x | m < u x} :=
    measurableSet_lt (α:=I) measurable_const hu
  exact Measurable.ite ((hm hi).inter (hm hj)) (hf.comp
    ((Measurable.ite (hm hg.fst) (Measurable.ite (hm hg.snd.fst) hj hi) hg.fst).prodMk
      ((Measurable.ite (hm hg.snd.fst) (Measurable.ite (hm hg.snd.snd) hj hi) hg.snd.fst).prodMk
        (Measurable.ite (hm hg.snd.snd) hi hg.snd.snd)))) (hf.comp hg)

lemma clone_meas (hf : Measurable f) (m i j : I) : Measurable (clone f m i j) :=
  clone_fun hf measurable_const measurable_const measurable_id

#print axioms plan_mp
end Colouring.Continuum.Terminal
