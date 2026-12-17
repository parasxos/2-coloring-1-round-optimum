module

public import StrictTerminal

@[expose] public section


/-!
P09. A coupling of the two consecutive windows with two auxiliary
independent ranks. The eight possible rearrangements are disjoint
involutions on measurable sets, so their union preserves volume.
-/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Terminal

abbrev Sample := I × I × Tree.Quad

inductive Plan where
  | stay | one | two | three | four | first | middle | last
  deriving DecidableEq

instance : Fintype Plan :=
  ⟨{.stay,.one,.two,.three,.four,.first,.middle,.last}, by intro x; cases x <;> simp⟩

instance : MeasurableSpace Plan := ⊤
instance : MeasurableSingletonClass Plan := ⟨fun _ => trivial⟩

def perm (r : Plan) : Sample → Sample
  | (i,j,a,b,c,d) => match r with
    | .stay => (i,j,a,b,c,d)
    | .one => (a,j,i,b,c,d)
    | .two => (b,j,a,i,c,d)
    | .three => (c,j,a,b,i,d)
    | .four => (d,j,a,b,c,i)
    | .first => (b,a,j,i,c,d)
    | .middle => (c,b,a,j,i,d)
    | .last => (d,c,a,b,j,i)

lemma perm_cancel (r : Plan) (x : Sample) : perm r (perm r x) = x := by
  rcases x with ⟨i,j,a,b,c,d⟩; cases r <;> rfl

private def flip01 {X : Type} (x : I × I × X) : I × I × X :=
  (x.2.1,x.1,x.2.2)

private lemma swap_mp (X : Type) [MeasureSpace X] [SigmaFinite (volume : Measure X)] :
    MeasurePreserving (flip01 (X:=X)) volume volume :=
  volume_preserving_prodAssoc.comp ((Measure.measurePreserving_swap.prod
    (MeasurePreserving.id volume)).comp (MeasurePreserving.symm MeasurableEquiv.prodAssoc
      volume_preserving_prodAssoc))

private lemma shift {X : Type} [MeasureSpace X] [SigmaFinite (volume : Measure X)]
    {g : I × X → I × X} (h : MeasurePreserving g volume volume) :
    MeasurePreserving (fun x : I × I × X =>
      ((g (x.1,x.2.2)).1,x.2.1,(g (x.1,x.2.2)).2)) volume volume :=
  (swap_mp _).comp (((MeasurePreserving.id volume).prod h).comp (swap_mp _))

lemma perm_mp (r : Plan) : MeasurePreserving (perm r) volume volume := by
  cases r
  · exact MeasurePreserving.id volume
  · exact shift (swap_mp _)
  · exact shift (shift (swap_mp _))
  · exact shift (shift (shift (swap_mp _)))
  · exact shift (shift (shift (shift (show MeasurePreserving (Prod.swap : I × I → I × I)
      volume volume from Measure.measurePreserving_swap))))
  · exact (shift (shift (swap_mp _))).comp ((MeasurePreserving.id volume).prod (swap_mp _))
  · exact (shift (shift (shift (swap_mp _)))).comp
      ((MeasurePreserving.id volume).prod (shift (swap_mp _)))
  · exact (shift (shift (shift (shift (show MeasurePreserving (Prod.swap : I × I → I × I)
      volume volume from Measure.measurePreserving_swap))))).comp
      ((MeasurePreserving.id volume).prod (shift (shift (swap_mp _))))

def route (kind : Sample → Plan) (x : Sample) := perm (kind x) x

lemma route_mp {kind : Sample → Plan} (hm : Measurable kind)
    (hs : ∀ x, kind (route kind x) = kind x) :
    MeasurePreserving (route kind) volume volume := by
  let cell (r : Plan) := {x | kind x = r}
  have mc (r : Plan) : MeasurableSet (cell r) := measurableSet_eq_fun hm measurable_const
  have inv (r : Plan) (x : Sample) : perm r x ∈ cell r ↔ x ∈ cell r := by
    have e (y : Sample) (h : y ∈ cell r) : perm r y ∈ cell r := by
      have he := hs y
      unfold route at he
      rw [show kind y = r from h] at he
      exact he
    exact ⟨fun h => perm_cancel r x ▸ e _ h, e x⟩
  have he (S : Set Sample) :
      route kind ⁻¹' S = ⋃ r, perm r ⁻¹' (S ∩ cell r) := by
    ext x; simp only [mem_preimage,mem_iUnion,mem_inter_iff,inv]
    exact ⟨fun h => ⟨kind x,h,rfl⟩,fun ⟨r,h,e⟩ => by
      change kind x = r at e; rw [route,e]; exact h⟩
  have hm' : Measurable (route kind) := by
    intro S h
    rw [he]
    exact MeasurableSet.iUnion fun r => ((h.inter (mc r)).preimage (perm_mp r).measurable)
  refine ⟨hm',Measure.ext fun S h => ?_⟩
  rw [Measure.map_apply hm' h,he]
  have hu : S = ⋃ r, S ∩ cell r := by
    ext x; simp only [mem_iUnion,mem_inter_iff]
    exact ⟨fun h => ⟨kind x,h,rfl⟩,fun ⟨_,h,_⟩ => h⟩
  have d₁ : Pairwise (fun i j => Disjoint (perm i ⁻¹' (S ∩ cell i)) (perm j ⁻¹' (S ∩ cell j))) :=
    fun i j hn => disjoint_left.mpr fun x hi hj => hn
      ((show kind x = i from (inv _ _).mp hi.2).symm.trans ((inv _ _).mp hj.2))
  have d₂ : Pairwise (fun i j => Disjoint (S ∩ cell i) (S ∩ cell j)) :=
    fun i j hn => disjoint_left.mpr fun x hi hj => hn ((show kind x = i from hi.2).symm.trans hj.2)
  rw [measure_iUnion d₁ (fun r => (h.inter (mc r)).preimage (perm_mp r).measurable)]
  have he' := measure_iUnion (μ:=volume) d₂ (fun r => h.inter (mc r))
  rw [← hu] at he'
  rw [he']
  exact tsum_congr fun r => (perm_mp r).measure_preimage (h.inter (mc r)).nullMeasurableSet

#print axioms route_mp
end Colouring.Continuum.Terminal
