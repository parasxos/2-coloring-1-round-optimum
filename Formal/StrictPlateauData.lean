module

public import StrictCurves
public import Zero
public import SharpMiddleProduct

@[expose] public section


/-!
Z05 and Z07. Coordinates on the central interval. For the two height
bounds one can use the actual value at each endpoint, including when
a trace jumps there. Only monotonicity on either side is used.
-/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.ZPlateau

def q (f : Rule) := (lowerCut f:ℝ)
def t (f : Rule) := q (flipOuter f)
def u (f : Rule) := 1-q f-t f
def edge (f : Rule) := σ (lowerCut (flipOuter f))
def core (f : Rule) := Ioo (lowerCut f) (edge f)
def d (f : Rule) := tailWidth f (edge f)
def e (f : Rule) := d (flipOuter f)
def D (f : Rule) := d f / t f
def E (f : Rule) := e f / q f
def scale (f : Rule) := q f*t f*u f
def s (f : Rule) := Real.sqrt (j f/scale f)
def A (f : Rule) := inverseTrace f
def B (f : Rule) (i : I) := inverseTrace (flipOuter f) (σ i)
def a (f : Rule) := tailWidth f
def b (f : Rule) (i : I) := tailWidth (flipOuter f) (σ i)

variable {f : Rule}

lemma qt (h : Selected f) :
    0 < t f ∧ t f ≤ q f ∧ 0 < u f ∧ 0 < j f ∧ j f ≤ scale f ∧ 0 ≤ H f := by
  obtain ⟨l,r,v,k,z,w,_⟩ := h.localization
  exact ⟨lt_trans (by norm_num) l,r,lt_trans (by norm_num) v,lt_trans (by norm_num) k,z,w⟩

lemma qpos (h : Selected f) : 0 < q f := (qt h).1.trans_le (qt h).2.1
lemma tpos (h : Selected f) : 0 < t f := (qt h).1
lemma upos (h : Selected f) : 0 < u f := (qt h).2.2.1
lemma spos (h : Selected f) : 0 < scale f :=
  mul_pos (mul_pos (qpos h) (tpos h)) (upos h)

lemma u_edge (f : Rule) : u f = (edge f:ℝ) - q f := by
  change 1-q f-t f = 1-t f-q f
  ring

lemma core_length (h : Selected f) : volume.real (core f) = u f := by
  have lt : lowerCut f < edge f := (show q f < (edge f:ℝ) from sub_pos.mp ((u_edge f).symm.trans_gt (upos h)))
  exact (massIoo lt.le).trans (u_edge f).symm

lemma core_flip {i : I} (hi : i ∈ core f) : σ i ∈ core (flipOuter f) := by
  have e : lowerCut (flipOuter f) < σ i := by
    rw [← unitInterval.symm_lt_symm,unitInterval.symm_symm]
    exact hi.2
  exact ⟨e,unitInterval.symm_lt_symm.mpr hi.1⟩

lemma inv_bounds (f : Rule) (i : I) : A f i ∈ Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg,measureReal_le_one⟩

lemma inverse_zero {i : I} (hi : i < lowerCut f) : A f i = 0 := by
  have sub : {x | upperTrace f x ≤ i} ⊆ ({0} : Set I) := by
    intro x hx
    by_contra he
    have e : 0 < x := lt_of_le_of_ne x.2.1 (Ne.symm he)
    exact hi.not_ge ((lowerCut_le_upperTrace f e).trans hx)
  exact measureReal_mono_null sub (by rw [measureReal_def,measure_singleton,ENNReal.toReal_zero])

lemma core_inverse (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    {i : I} (hi : i ∈ core f) : A f i ≤ q f := by
  have sub : {x | upperTrace f x ≤ i} ⊆ Iic (lowerCut f) := by
    intro x hx
    change x ≤ lowerCut f
    by_contra! h'
    have v : edge f ≤ upperTrace f x := exterior_trace hf ha h h'
    exact hi.2.not_ge (v.trans hx)
  have e := measureReal_mono (μ:=volume) sub
  rw [measureReal_def volume (Iic _),unitInterval.volume_Iic,
    ENNReal.toReal_ofReal (lowerCut f).2.1] at e
  exact e

lemma core_tail (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    {i : I} (hi : i ∈ core f) : d f ≤ a f i ∧ a f i ≤ t f := by
  refine ⟨tailWidth_anti ha hi.2.le,?_⟩
  have e := exterior_trace hf ha h hi.1
  exact sub_le_comm.mp e

lemma core_bounds (h : Selected f) {i : I} (hi : i ∈ core f) :
    A f i ≤ q f ∧ B f i ≤ t f ∧ d f ≤ a f i ∧ a f i ≤ t f ∧
      e f ≤ b f i ∧ b f i ≤ q f := by
  have hm := flipOuter_minimal h.meas h.min
  have left := core_tail h.meas h.alt h.min hi
  have right := core_tail (flipOuter_meas h.meas) (flipOuter_alt h.alt) hm (core_flip hi)
  exact ⟨core_inverse h.meas h.alt h.min hi,
    core_inverse (flipOuter_meas h.meas) (flipOuter_alt h.alt) hm (core_flip hi),
    left.1,left.2,right⟩

lemma shape (h : Selected f) :
    0 ≤ D f ∧ D f ≤ 1 ∧ 0 ≤ E f ∧ E f ≤ 1 ∧ 0 ≤ s f ∧ s f ≤ 1 ∧
      scale f*(s f)^2 = j f := by
  obtain ⟨i,hi⟩ := exists_between (show lowerCut f < edge f from
    (show q f < (edge f:ℝ) from sub_pos.mp ((u_edge f).symm.trans_gt (upos h))))
  obtain ⟨_,_,hd,ht,he,hq⟩ := core_bounds h hi
  have jl := (qt h).2.2.2.1
  have ju := (qt h).2.2.2.2.1
  have z : 0 < j f/scale f := div_pos jl (spos h)
  exact ⟨div_nonneg (tailWidth_box _ _).1 (tpos h).le,
    (div_le_one (tpos h)).mpr (hd.trans ht),div_nonneg (tailWidth_box _ _).1 (qpos h).le,
    (div_le_one (qpos h)).mpr (he.trans hq),Real.sqrt_nonneg _,
    Real.sqrt_le_one.mpr ((div_le_one (spos h)).mpr ju),
    by rw [s,Real.sq_sqrt z.le,mul_div_cancel₀ _ (spos h).ne']⟩

#print axioms core_bounds
#print axioms shape
end Colouring.Continuum.ZPlateau
