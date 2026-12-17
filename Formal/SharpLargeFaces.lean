module

public import SharpLargeCost

@[expose] public section


/-! A12. Exact face identities on the band and the residual square. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip
open Collapse (Bounded)

variable {f g : Rule} {e X s m l y z ξ : I} (a : Endpoint f g e X s m)
  (b : FlatLow f (lowerCut (flipOuter f))) (hl : edge g < σ l)

abbrev gap (g : Rule) := q g-t g
abbrev height (g : Rule) (l : I) := (σ l:ℝ)-edge g
abbrev dA (g : Rule) (l y : I) :=
  gap g-row (small g) (lowerCut g) (centralTrace g l) y
abbrev nA (g : Rule) (l y : I) :=
  Strip.L g l-col (lowerCut g) (σ l) (centralTrace g l) y
abbrev rr (g : Rule) (l : I) := row (small g) (σ l) (centralTrace g l)
abbrev cc (g : Rule) (l : I) := col (small g) (σ l) (centralTrace g l)
abbrev ri (g : Rule) (l : I) := row (small g) (σ l) (incomingTrace g l)
abbrev ck (g : Rule) (l : I) := col (small g) (σ l) (outgoingTrace g l)

def total (g : Rule) (l y : I) :=
  (1-2*t g)*rr g l y +
    left g (σ l) (incomingTrace g l) (centralTrace g l) y +
    right g (σ l) (centralTrace g l) (outgoingTrace g l) y

lemma total_bd (hg : Measurable g) (l : I) : Bounded (total g l) := by
  have hr := row_bd (central_bd hg l) (small g) (σ l)
  have hc := col_bd (central_bd hg l) (small g) (σ l)
  have hi := row_bd (incoming_bd hg l) (small g) (σ l)
  have hk := col_bd (outgoing_bd hg l) (small g) (σ l)
  have hu := Bounded.const (X:=I) (1-2*t g)
  exact ((hu.mul hr).add (((hu.sub hc).mul hi).sub (row_bd (Fwd_bd hg l) _ _))).add
    (((hu.sub hr).mul hk).sub (col_bd (Bwd_bd hg l) _ _))

lemma total_eq (hg : Measurable g) (l : I) :
    trace g l = ∫ y in domain g l, total g l y := by
  have hr := row_bd (central_bd hg l) (small g) (σ l)
  have hc := col_bd (central_bd hg l) (small g) (σ l)
  have hi := row_bd (incoming_bd hg l) (small g) (σ l)
  have hk := col_bd (outgoing_bd hg l) (small g) (σ l)
  have hu := Bounded.const (X:=I) (1-2*t g)
  have hb : Bounded (left g (σ l) (incomingTrace g l) (centralTrace g l)) :=
    ((hu.sub hc).mul hi).sub (row_bd (Fwd_bd hg l) _ _)
  have he : Bounded (right g (σ l) (centralTrace g l) (outgoingTrace g l)) :=
    ((hu.sub hr).mul hk).sub (col_bd (Bwd_bd hg l) _ _)
  unfold trace directed total
  rw [integral_add (((hu.mul hr).add hb).int.integrableOn) he.int.integrableOn,
    integral_add (hu.mul hr).int.integrableOn hb.int.integrableOn,integral_const_mul]

lemma dA_bd (hg : Measurable g) (l : I) : Bounded (dA g l) :=
  (Bounded.const _).sub (row_bd (central_bd hg l) _ _)
lemma nA_bd (hg : Measurable g) (l : I) : Bounded (nA g l) :=
  (Bounded.const _).sub (col_bd (central_bd hg l) _ _)

lemma gap_id (g : Rule) : 1-2*t g = u g+gap g := by unfold gap u;ring
lemma height_id (g : Rule) (l : I) : Strip.L g l = u g+height g l := by
  rw [u_edge]; unfold Strip.L height;ring

include a
lemma dA_range (l y : I) : dA g l y ∈ Icc (0:ℝ) (gap g) := by
  refine ⟨sub_nonneg.mpr ?_,sub_le_self _ (integral_nonneg (fun _ => (ind_box _ _).1))⟩
  have hh : row (small g) (lowerCut g) (centralTrace g l) y ≤ ∫ _ in Strip.band g, (1:ℝ) :=
    setIntegral_mono_on ((central_bd a.flat.meas l).comp
      (measurable_const.prodMk measurable_id)).int.integrableOn (integrable_const _)
      measurableSet_Ioo (fun _ _ => (ind_box _ _).2)
  rwa [setIntegral_const,smul_eq_mul,mul_one,band_mass a.term.sel] at hh

include hl
lemma dA_mass : (∫ ξ in Strip.band g, nA g l ξ) = ∫ y in J g l, dA g l y := by
  have hi : Integrable (centralTrace g l)
      ((volume.restrict (J g l)).prod (volume.restrict (Strip.band g))) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact (central_bd a.flat.meas l).int.integrableOn
  have he : (∫ x in J g l, row (small g) (lowerCut g) (centralTrace g l) x) =
      (∫ ξ in Strip.band g, col (lowerCut g) (σ l) (centralTrace g l) ξ) :=
    integral_integral_swap (f:=fun x y => centralTrace g l (x,y)) hi
  unfold nA dA
  rw [integral_sub (integrable_const _) (col_bd (central_bd a.flat.meas l) _ _).int.integrableOn,
    integral_sub (integrable_const _) (row_bd (central_bd a.flat.meas l) _ _).int.integrableOn,
    he,setIntegral_const,setIntegral_const,band_mass a.term.sel,massIoo ((left_core a.term.sel).trans hl).le,
    smul_eq_mul,smul_eq_mul,mul_comm (q g-t g)]
  rfl

lemma split_row {A : Pair → ℝ} (h : Bounded A) (y : I) :
    row (small g) (σ l) A y = row (small g) (lowerCut g) A y + row (lowerCut g) (σ l) A y :=
  split_interval (h.comp (measurable_const.prodMk measurable_id)).int a.term.sel.orient
    ((left_core a.term.sel).trans hl).le

lemma split_col {A : Pair → ℝ} (h : Bounded A) (y : I) :
    col (small g) (σ l) A y = col (small g) (lowerCut g) A y + col (lowerCut g) (σ l) A y :=
  split_interval (h.comp (measurable_id.prodMk measurable_const)).int a.term.sel.orient
    ((left_core a.term.sel).trans hl).le

lemma ri_bound (y : I) :
    ri g l y ≤ gap g + row (lowerCut g) (σ l) (incomingTrace g l) y := by
  rw [ri,split_row a hl (incoming_bd a.flat.meas l)]
  refine add_le_add_left ?_ _
  have hh : row (small g) (lowerCut g) (incomingTrace g l) y ≤ ∫ _ in Strip.band g, (1:ℝ) :=
    setIntegral_mono_on ((incoming_bd a.flat.meas l).comp
      (measurable_const.prodMk measurable_id)).int.integrableOn (integrable_const _)
      measurableSet_Ioo (fun _ _ => (ind_box _ _).2)
  rwa [setIntegral_const,smul_eq_mul,mul_one,band_mass a.term.sel] at hh

lemma rr_eq (y : I) : rr g l y = gap g-dA g l y+(Strip.L g l-M g l y) := by
  rw [rr,split_row a hl (central_bd a.flat.meas l),dA,M,sub_sub_cancel,sub_sub_cancel]

include b
lemma cc_eq (hy : y < σ l) : cc g l y = gap g+(Strip.L g l-nA g l y) := by
  have he : col (small g) (lowerCut g) (centralTrace g l) y = ∫ _ in Strip.band g, (1:ℝ) :=
    setIntegral_congr_fun measurableSet_Ioo (fun _ h => band_central a b hl h.2 hy)
  rw [cc,split_col a hl (central_bd a.flat.meas l),he,nA,sub_sub_cancel,
    setIntegral_const,smul_eq_mul,mul_one,band_mass a.term.sel]

lemma rr_band (hξ : ξ∈Strip.band g) : rr g l ξ = Strip.L g l+gap g := by
  have he : rr g l ξ = ∫ _ in domain g l, (1:ℝ) :=
    setIntegral_congr_fun measurableSet_Ioo (fun _ h => band_central a b hl hξ.2 h.2)
  rw [he,setIntegral_const,smul_eq_mul,mul_one,
    massIoo (a.term.sel.orient.trans ((left_core a.term.sel).trans hl).le)]
  unfold Strip.L gap t q
  ring

lemma ck_band (hξ : ξ∈Strip.band g) : ck g l ξ = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero (fun _ h => band_last a b hl hξ.2 h.1)

lemma ck_eq : ∀ᵐ y:I, y∈J g l → ck g l y = gap g-exc g y+kLength g l y := by
  filter_upwards [last_pin a b hl] with y hy h
  rw [ck,split_col a hl (outgoing_bd a.flat.meas l)]
  exact congrArg (· + kLength g l y) (hy h.1)

#print axioms ck_eq
#print axioms dA_mass
#print axioms total_eq
end Colouring.Continuum.Large
