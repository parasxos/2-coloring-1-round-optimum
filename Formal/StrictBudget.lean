module

public import StrictJoint
public import TreeNullCap

@[expose] public section


/-! E06 and P02. Normalize the budget by the attainable binary value,
without assuming it to be the unrestricted optimum. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Intermediate
open ZPlateau
variable {f : Rule} {k : ℝ}

def T₀ (f : Rule) := area (flipOuter f)-overflow f
def W₀ (f : Rule) := area f-(q f-t f)*(u f-T₀ f/t f)
def G₀ (f : Rule) (k : ℝ) := (t f)^2*u f-Sharp.base ((1-k)/2)

structure Budget (f : Rule) (k : ℝ) : Prop where
  sel : Selected f
  binary : Sharp.BinaryMinimum gamma k
  unequal : t f<q f
  Wpos : 0 ≤ W₀ f
  bound : 0.87*t f*(W₀ f+T₀ f) ≤ G₀ f k
  top : H f ≤ (W₀ f)^2/(4*(u f-T₀ f/t f))

lemma overflow_pos (f : Rule) : 0 ≤ overflow f :=
  integral_nonneg fun _ => le_max_right _ _

lemma attained (h : Selected f) (hk : Sharp.BinaryMinimum gamma k) :
    Sharp.base ((1-k)/2) ≤ j f + H f := by
  rw [h.identity,Sharp.κ₀,Sharp.base,show 1-2*((1-k)/2) = k by ring,← hk.euler]
  linarith only [hk.attainable.2]

private lemma window {t q v : ℝ} (ht : 0<t) (hd : t<q)
    (hv : 0.37230 < v) (hv' : v < 0.37269) (hv₀ : 0.03536 < Sharp.base v)
    (hg : Sharp.base v ≤ t^2*(1-q-t)) :
    0.29<t ∧ t<v ∧ q-t < 0.64*(v-t) ∧ q<v ∧ 0.254 < 1-q-t ∧ q-t < 0.02 ∧
      t^2*(1-q-t)-Sharp.base v < 0.00168 := by
  unfold Sharp.base at hg hv₀ ⊢
  have hc : v^2*(1-2*v) < t^2*(1-2*t) := by
    linarith only [hg,mul_pos (sq_pos_of_pos ht) (sub_pos.mpr hd)]
  have l : 0.29<t := by
    by_contra! h
    have hh : 0 ≤ t+0.29-2*(t^2+t*0.29+0.29^2) := by nlinarith
    linarith only [hc,hv₀,mul_nonneg (sub_nonneg.mpr h) hh]
  have r : t<v := by
    by_contra! h
    have hh : 0 ≤ 2*(t^2+t*v+v^2)-t-v := by nlinarith [sq_nonneg (t-v)]
    linarith only [hc,mul_nonneg (sub_nonneg.mpr h) hh]
  have d : q-t < 0.64*(v-t) := by
    have hh : 2*(v^2+v*t+t^2)-v-t < 0.64*t^2 := by
      linarith only [mul_pos (sub_pos.mpr r) (show 0 < 2*v-1+1.36*(v+t) by linarith),
        mul_pos (show 0 < v by linarith) (show 0 < 2-5.36*v by linarith)]
    apply lt_of_mul_lt_mul_left _ (sq_nonneg t)
    linarith only [hg,mul_pos (sub_pos.mpr r) (sub_pos.mpr hh)]
  have b : t^2*(1-2*t) ≤ 1/27 := by
    linarith only [mul_nonneg (sq_nonneg (t-1/3)) (show 0 ≤ 2*t+1/3 by positivity)]
  have d' : q-t < 0.02 := by
    linarith only [b,hg,hv₀,mul_nonneg (sub_nonneg.mpr hd.le)
      (sub_nonneg.mpr (pow_le_pow_left₀ (by norm_num) l.le 2))]
  exact ⟨l,r,d,by linarith,by linarith,d',
    by linarith only [hv₀,b,mul_pos (sq_pos_of_pos ht) (sub_pos.mpr hd)]⟩

structure Range (f : Rule) (k : ℝ) : Prop where
  low : 0.29<t f
  middle : t f<(1-k)/2
  small : q f-t f < 0.64*((1-k)/2-t f)
  high : q f<(1-k)/2
  room : 0.254 < u f
  gap : q f-t f < 0.02
  ceiling : G₀ f k < 0.00168

lemma range_of (h : Selected f) (hk : Sharp.BinaryMinimum gamma k) (hd : t f < q f)
    (hg : 0 ≤ G₀ f k) : Range f k := by
  obtain ⟨a,b,c,d,e,l,r⟩ := window (tpos h) hd hk.bounds.1 hk.bounds.2 hk.base_lower
    (sub_nonneg.mp hg)
  exact ⟨a,b,c,d,e,l,r⟩

theorem Budget.range (b : Budget f k) : Range f k :=
  range_of b.sel b.binary b.unequal
    ((mul_nonneg (mul_nonneg (by norm_num) (tpos b.sel).le)
      (add_nonneg b.Wpos (clipped_nonneg b.sel).2)).trans b.bound)

theorem Budget.total (b : Budget f k) : W₀ f+T₀ f < 0.0067 := by
  have hl := b.range.low
  linarith only [b.range.ceiling,b.bound,mul_nonneg (sub_nonneg.mpr hl.le)
    (add_nonneg b.Wpos (clipped_nonneg b.sel).2 : 0 ≤ W₀ f+T₀ f)]

lemma Budget.reserve (b : Budget f k) : 0.23 < u f-T₀ f/t f := by
  have e : T₀ f/t f < 0.024 :=
    (div_lt_iff₀ (tpos b.sel)).mpr (by linarith only [b.total,b.Wpos,b.range.low])
  linarith only [e,b.range.room]

#print axioms Budget.range
#print axioms Budget.total
end Colouring.Continuum.Intermediate
