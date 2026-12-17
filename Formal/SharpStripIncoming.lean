module

public import SharpStripLoss

@[expose] public section


/-! A07. Apply the first exterior chord before discarding the
distinction between row and column lengths. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
open Collapse (Bounded)

variable {f g h : Rule} {e X s m l y : I} {p : Blocks}

lemma flip_trace (g : Rule) (l : I) (y : I) :
    (∫ z in Ioo (lowerCut g) (σ l), incomingTrace g l (y,z)) =
      ∫ z in Ioo (lowerCut g) (σ l), outgoingTrace (flipOuter g) l (z,y) := rfl

lemma rows_cap (g : Rule) (hl : lowerCut g ≤ σ l) : rows g l ≤ L g l :=
  (measureReal_mono (μ:=volume) (show F g l ⊆ J g l from fun _ h => h.1)).trans_eq (massIoo hl)

lemma cols_cap (g : Rule) (hl : lowerCut g ≤ σ l) : cols g l ≤ L g l :=
  (measureReal_mono (μ:=volume) (show fullCols (lowerCut g) (σ l) (centralTrace g l) ⊆ J g l
    from fun _ h => h.1)).trans_eq (massIoo hl)

lemma i_rows (hg : Measurable g) (ha : Alternating g) (hy : y < σ l) :
    row (lowerCut g) (σ l) (incomingTrace g l) y ≤ cols g l := by
  have hm := fullCols_meas (central_bd hg l) (lowerCut g) (σ l)
  rw [cols,← integral_indicator_one hm]
  apply le_trans _ (setIntegral_le_integral (s:=J g l)
    ((integrable_const 1).indicator hm) (Eventually.of_forall fun x => (ind_box _ _).1))
  apply setIntegral_mono_on
    ((incoming_bd hg l).comp (measurable_const.prodMk measurable_id)).int.integrableOn
    ((integrable_const 1).indicator hm).integrableOn measurableSet_Ioo
  intro z hz
  by_cases hh : inDeg g (y,z) ≤ l
  · rw [indicator_of_mem (in_support ha hy hz hh)]
    simp [incomingTrace,hh]
  dsimp only [id_eq,incomingTrace]
  rw [indicator_of_notMem (show (y,z)∉{p | inDeg g p≤l} from hh)]
  exact (ind_box _ _).1

lemma missing_col (hg : Measurable g) (l : I) :
    (∫ x in J g l, L g l-col (lowerCut g) (σ l) (centralTrace g l) x) = dM g l := by
  have hi : Integrable (centralTrace g l)
      ((volume.restrict (J g l)).prod (volume.restrict (J g l))) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact (central_bd hg l).int.integrableOn
  have he : (∫ x in J g l, row (lowerCut g) (σ l) (centralTrace g l) x) =
      (∫ x in J g l, col (lowerCut g) (σ l) (centralTrace g l) x) :=
    integral_integral_swap (f:=fun x y => centralTrace g l (x,y)) hi
  change _ = ∫ x in J g l, L g l-row (lowerCut g) (σ l) (centralTrace g l) x
  rw [integral_sub (integrable_const _) (col_bd (central_bd hg l) _ _).int.integrableOn,
    integral_sub (integrable_const _) (row_bd (central_bd hg l) _ _).int.integrableOn,he]

lemma missing_pos (hg : Measurable g) (h : lowerCut g ≤ σ l) (hp : rows g l < L g l) :
    0 < dM g l := by
  by_contra! h'
  have he : ∀ᵐ x, x∈J g l → M g l x=0 := by
    have hh := (integral_eq_zero_iff_of_nonneg (μ:=volume.restrict (J g l))
      (show 0 ≤ M g l from M_pos hg h) (M_bd hg l).int.integrableOn).mp
      (le_antisymm h' (missing_nonneg hg h))
    rwa [EventuallyEq,ae_restrict_iff' measurableSet_Ioo] at hh
  have hs : J g l ≤ᵐ[volume] F g l :=
    he.mono fun _ h x => ⟨x,(sub_eq_zero.mp (h x)).symm⟩
  have hh := len_ae hs
  rw [J,massIoo h] at hh
  exact hp.not_ge hh

variable (a : Endpoint f g e X s m) (b : Prefix f g h l p)
include a b

theorem incoming_gain : IGain g l ≤ cols g l*slope (L g l) (u g) (rows g l)*dM g l := by
  have hg := a.flat.meas
  have hh := a.flat.alt
  have hi := (child_gap a b).1
  have hu : u g ≤ L g l := by
    rw [L_eq]
    exact le_add_of_nonneg_right (sub_nonneg.mpr (show (l:ℝ)≤t g from b.flat.trans a.firstLow_term.leR))
  have hr := row_bd (incoming_bd hg l) (lowerCut g) (σ l)
  have hc := col_bd (central_bd hg l) (lowerCut g) (σ l)
  unfold IGain
  simp_rw [integral_mul_const]
  rw [← missing_col hg,← integral_const_mul]
  refine setIntegral_mono_on (hr.mul ((Bounded.const _).sub hc)).int.integrableOn
    (((Bounded.const _).mul ((Bounded.const _).sub hc)).int.integrableOn) measurableSet_Ioo ?_
  intro y hy
  have hl := col_floor hg hh hy
  have ht : col (lowerCut g) (σ l) (centralTrace g l) y ≤ L g l :=
    row_cap (flipOuter_meas hg) hi.le y
  have hb := chord hu hl ht
  have hn : 0 ≤ row (lowerCut g) (σ l) (incomingTrace g l) y :=
    integral_nonneg fun _ => (ind_box _ _).1
  rw [mul_assoc (cols g l)]
  exact (mul_le_mul_of_nonneg_left hb hn).trans (mul_le_mul_of_nonneg_right
    (i_rows hg hh hy.2) (mul_nonneg (slope_nonneg (rows_cap g hi.le)) (sub_nonneg.mpr ht)))

#print axioms incoming_gain
end Colouring.Continuum.Strip
