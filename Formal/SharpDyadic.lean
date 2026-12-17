module

public import Mathlib

@[expose] public section


/-! Exact dyadic enclosures with unbounded signed numerators.
The scale agrees with the discovery checker. Division by an interval
whose lower endpoint is not positive invalidates that computation.
Only valid intervals can discharge a comparison. -/

namespace Colouring.Dyadic

def scale : ℤ := 17592186044416
structure Box where
  lo : ℤ
  hi : ℤ
  ok : Bool := true
  deriving Repr

namespace Box

def point (x : ℤ) : Box := ⟨x*scale,x*scale,true⟩
instance (n : ℕ) : OfNat Box n := ⟨point n⟩

def add (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi,a.ok && b.ok⟩
def neg (a : Box) : Box := ⟨-a.hi,-a.lo,a.ok⟩
def sub (a b : Box) : Box := ⟨a.lo-b.hi,a.hi-b.lo,a.ok && b.ok⟩
def mul (a b : Box) : Box :=
  let m := a.lo*b.lo
  let n := a.lo*b.hi
  let p := a.hi*b.lo
  let q := a.hi*b.hi
  ⟨min (min m n) (min p q) / scale,
    -(-max (max m n) (max p q) / scale),a.ok && b.ok⟩
def div (a b : Box) : Box :=
  ⟨a.lo*scale/(if a.lo < 0 then b.lo else b.hi),
    -(-a.hi*scale/(if -a.hi < 0 then b.lo else b.hi)),a.ok && b.ok && decide (0 < b.lo)⟩
instance : Add Box := ⟨add⟩
instance : Neg Box := ⟨neg⟩
instance : Sub Box := ⟨sub⟩
instance : Mul Box := ⟨mul⟩
instance : Div Box := ⟨div⟩
def cap (a b : Box) : Box := ⟨a.lo,min a.hi b.hi,a.ok && b.ok⟩
def raise (a b : Box) : Box := ⟨max a.lo b.lo,a.hi,a.ok && b.ok⟩
def span (a b : Box) : Box := ⟨a.lo,b.hi,a.ok && b.ok⟩
def bot (a b : Box) : Box := ⟨min a.lo b.lo,min a.hi b.hi,a.ok && b.ok⟩
def top (a b : Box) : Box := ⟨max a.lo b.lo,max a.hi b.hi,a.ok && b.ok⟩
def sq (a : Box) : Box := (a*a).raise 0
def cube (a : Box) : Box := a.sq*a
def pos (a : Box) : Bool := a.ok && decide (0 < a.lo)
def negative (a : Box) : Bool := a.ok && decide (a.hi < 0)
def below (a b : Box) : Bool := a.ok && b.ok && decide (a.hi < b.lo)
def empty (a : Box) : Bool := a.ok && decide (a.hi < a.lo)

noncomputable section

def value (n : ℤ) := (n:ℝ)/(scale:ℝ)

def Holds (a : Box) (x : ℝ) : Prop := a.ok = true → value a.lo ≤ x ∧ x ≤ value a.hi

lemma scale_pos : 0 < (scale:ℝ) := by norm_num [scale]
lemma val_mono : Monotone value :=
  fun _ _ h => div_le_div_of_nonneg_right (by exact_mod_cast h) scale_pos.le
lemma val_strict : StrictMono value :=
  fun _ _ h => div_lt_div_of_pos_right (by exact_mod_cast h) scale_pos

@[simp] lemma val_zero : value 0 = 0 := by simp [value]
@[simp] lemma val_neg (x : ℤ) : value (-x) = -value x := by simp [value,neg_div]
@[simp] lemma val_add (x y : ℤ) : value (x+y) = value x+value y := by simp [value,add_div]
@[simp] lemma val_sub (x y : ℤ) : value (x-y) = value x-value y := by simp [value,sub_div]
@[simp] lemma val_min (x y : ℤ) : value (min x y) = min (value x) (value y) := val_mono.map_min
@[simp] lemma val_max (x y : ℤ) : value (max x y) = max (value x) (value y) := val_mono.map_max

variable {a b : Box} {x y : ℝ}

theorem point_holds (n : ℤ) : (point n).Holds n := by
  intro _
  have h := scale_pos
  simp [point,value,h.ne']

theorem nat_holds (n : ℕ) : (point n).Holds n := by simpa using point_holds (n:ℤ)

theorem Holds.add (ha : a.Holds x) (hb : b.Holds y) : (a+b).Holds (x+y) := by
  intro h
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
  change value (a.lo+b.lo) ≤ _ ∧ _ ≤ value (a.hi+b.hi)
  rw [val_add,val_add]
  exact ⟨add_le_add (ha p).1 (hb q).1,add_le_add (ha p).2 (hb q).2⟩

theorem Holds.neg (ha : a.Holds x) : (-a).Holds (-x) := by
  intro h
  change value (-a.hi) ≤ _ ∧ _ ≤ value (-a.lo)
  rw [val_neg,val_neg]
  exact ⟨neg_le_neg (ha h).2,neg_le_neg (ha h).1⟩

theorem Holds.sub (ha : a.Holds x) (hb : b.Holds y) : (a-b).Holds (x-y) := by
  intro h
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
  change value (a.lo-b.hi) ≤ _ ∧ _ ≤ value (a.hi-b.lo)
  rw [val_sub,val_sub]
  exact ⟨sub_le_sub (ha p).1 (hb q).2,sub_le_sub (ha p).2 (hb q).1⟩

theorem Holds.cap (ha : a.Holds x) (hb : b.Holds y) (hxy : x ≤ y) : (a.cap b).Holds x := by
  intro h
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨(ha p).1,(le_min (ha p).2 (hxy.trans (hb q).2)).trans_eq (val_min _ _).symm⟩

theorem Holds.raise (ha : a.Holds x) (hb : b.Holds y) (hxy : y ≤ x) : (a.raise b).Holds x := by
  intro h
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨(val_max _ _).trans_le (max_le (ha p).1 ((hb q).1.trans hxy)),(ha p).2⟩

theorem Holds.span {z : ℝ} (ha : a.Holds x) (hb : b.Holds y) (hx : x ≤ z) (hy : z ≤ y) :
    (a.span b).Holds z := by
  intro h
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨(ha p).1.trans hx,hy.trans (hb q).2⟩

theorem Holds.bot (ha : a.Holds x) (hb : b.Holds y) : (a.bot b).Holds (min x y) := by
  intro h
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨(val_min _ _).trans_le (min_le_min (ha p).1 (hb q).1),
    (min_le_min (ha p).2 (hb q).2).trans_eq (val_min _ _).symm⟩

theorem Holds.top (ha : a.Holds x) (hb : b.Holds y) : (a.top b).Holds (max x y) := by
  intro h
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨(val_max _ _).trans_le (max_le_max (ha p).1 (hb q).1),
    (max_le_max (ha p).2 (hb q).2).trans_eq (val_max _ _).symm⟩

theorem Holds.pos (ha : a.Holds x) (h : a.pos) : 0 < x := by
  simp only [Box.pos,Bool.and_eq_true,decide_eq_true_eq] at h
  exact val_zero.symm.trans_lt ((val_strict h.2).trans_le (ha h.1).1)

theorem Holds.negative (ha : a.Holds x) (h : a.negative) : x < 0 := by
  simp only [Box.negative,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ((ha h.1).2.trans_lt (val_strict h.2)).trans_eq val_zero

theorem Holds.below (ha : a.Holds x) (hb : b.Holds y) (h : a.below b) : x < y := by
  simp only [Box.below,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ((ha h.1.1).2.trans_lt (val_strict h.2)).trans_le (hb h.1.2).1

theorem Holds.not_empty (ha : a.Holds x) (h : a.empty) : False := by
  simp only [Box.empty,Bool.and_eq_true,decide_eq_true_eq] at h
  exact (val_strict h.2).not_ge ((ha h.1).1.trans (ha h.1).2)

end
end Box
end Colouring.Dyadic
