module

public import StrictMatchPins

@[expose] public section


/-! K05. Weighted shell decomposition with a free upper endpoint. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y z ξ : I} {p : Blocks}

variable (a:Source g r) (hl:cEdge g r < σ l)

def riseH (g:Rule) (r l:I) := (σ l:ℝ)-(cEdge g r:ℝ)
def bill (g:Rule) (r l y:I) := Large.total g l y+(r:ℝ)*(rr g l y+ri g l y+ck g l y)
def billTrace (g:Rule) (r l:I) := ∫ y in domain g l,bill g r l y
def basePrice (g:Rule) (r w:I) := (1+(r:ℝ)-2*t g)*((w:ℝ)-t g)^2 -
  ((w:ℝ)-cEdge g r)*(gap g*((w:ℝ)-q g)-WeightedLayer.total g)
lemma bill_bd (r:I) (hg:Measurable g) (l:I) : Bounded (bill g r l) :=
  (total_bd hg l).add ((Bounded.const _).mul
    (((row_bd (central_bd hg l) _ _).add (row_bd (incoming_bd hg l) _ _)).add
      (col_bd (outgoing_bd hg l) _ _)))
lemma kgap_id (r:I) (g:Rule) : 1+(r:ℝ)-2*t g=coreK g r+gap g := by
  unfold coreK gap; ring

include a
lemma span_id (l:I) : Strip.L g l = coreK g r + riseH g r l := by
  unfold Strip.L coreK riseH
  rw [a.edge];ring

lemma dA_range (l y : I) : dA g l y ∈ Icc (0:ℝ) (gap g) := by
  refine ⟨sub_nonneg.mpr ?_,sub_le_self _ (integral_nonneg (fun _ => (ind_box _ _).1))⟩
  have hh : row (small g) (lowerCut g) (centralTrace g l) y ≤ ∫ _ in Strip.band g, (1:ℝ) :=
    setIntegral_mono_on ((central_bd a.pins.state.meas l).comp
      (measurable_const.prodMk measurable_id)).int.integrableOn (integrable_const _)
      measurableSet_Ioo (fun _ _ => (ind_box _ _).2)
  rwa [setIntegral_const,smul_eq_mul,mul_one,a.mass] at hh

include hl
lemma dA_mass : (∫ ξ in Strip.band g, nA g l ξ) = ∫ y in J g l, dA g l y := by
  have hi : Integrable (centralTrace g l)
      ((volume.restrict (J g l)).prod (volume.restrict (Strip.band g))) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact (central_bd a.pins.state.meas l).int.integrableOn
  have he : (∫ x in J g l, row (small g) (lowerCut g) (centralTrace g l) x) =
      (∫ ξ in Strip.band g, col (lowerCut g) (σ l) (centralTrace g l) ξ) :=
    integral_integral_swap (f:=fun x y => centralTrace g l (x,y)) hi
  unfold nA dA
  rw [integral_sub (integrable_const _) (col_bd (central_bd a.pins.state.meas l) _ _).int.integrableOn,
    integral_sub (integrable_const _) (row_bd (central_bd a.pins.state.meas l) _ _).int.integrableOn,
    he,setIntegral_const,setIntegral_const,a.mass,massIoo ((a.qedge).trans hl).le,
    smul_eq_mul,smul_eq_mul,mul_comm (q g-t g)]
  rfl

lemma split_row {A : Pair → ℝ} (h : Bounded A) (y : I) :
    row (small g) (σ l) A y = row (small g) (lowerCut g) A y + row (lowerCut g) (σ l) A y :=
  split_interval (h.comp (measurable_const.prodMk measurable_id)).int a.pins.order.le
    ((a.qedge).trans hl).le

lemma split_col {A : Pair → ℝ} (h : Bounded A) (y : I) :
    col (small g) (σ l) A y = col (small g) (lowerCut g) A y + col (lowerCut g) (σ l) A y :=
  split_interval (h.comp (measurable_id.prodMk measurable_const)).int a.pins.order.le
    ((a.qedge).trans hl).le

lemma ri_bound (y : I) :
    ri g l y ≤ gap g + row (lowerCut g) (σ l) (incomingTrace g l) y := by
  rw [ri,split_row a hl (incoming_bd a.pins.state.meas l)]
  refine add_le_add_left ?_ _
  have hh : row (small g) (lowerCut g) (incomingTrace g l) y ≤ ∫ _ in Strip.band g, (1:ℝ) :=
    setIntegral_mono_on ((incoming_bd a.pins.state.meas l).comp
      (measurable_const.prodMk measurable_id)).int.integrableOn (integrable_const _)
      measurableSet_Ioo (fun _ _ => (ind_box _ _).2)
  rwa [setIntegral_const,smul_eq_mul,mul_one,a.mass] at hh

lemma rr_eq (y : I) : rr g l y = gap g-dA g l y+(Strip.L g l-M g l y) := by
  rw [rr,split_row a hl (central_bd a.pins.state.meas l),dA,M,sub_sub_cancel,sub_sub_cancel]

lemma cc_eq (hy : y < σ l) : cc g l y = gap g+(Strip.L g l-nA g l y) := by
  have he : col (small g) (lowerCut g) (centralTrace g l) y = ∫ _ in Strip.band g, (1:ℝ) :=
    setIntegral_congr_fun measurableSet_Ioo (fun _ h => band_central a hl h.2 hy)
  rw [cc,split_col a hl (central_bd a.pins.state.meas l),he,nA,sub_sub_cancel,
    setIntegral_const,smul_eq_mul,mul_one,a.mass]

lemma rr_band (hξ : ξ∈Strip.band g) : rr g l ξ = Strip.L g l+gap g := by
  have he : rr g l ξ = ∫ _ in domain g l, (1:ℝ) :=
    setIntegral_congr_fun measurableSet_Ioo (fun _ h => band_central a hl hξ.2 h.2)
  rw [he,setIntegral_const,smul_eq_mul,mul_one,
    massIoo (a.pins.order.le.trans ((a.qedge).trans hl).le)]
  unfold Strip.L gap t q
  ring

lemma ck_band (hξ : ξ∈Strip.band g) : ck g l ξ = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero (fun _ h => band_last a hl hξ.2 h.1)

lemma ck_eq : ∀ᵐ y:I, y∈J g l → ck g l y = gap g-exc g y+kLength g l y := by
  filter_upwards [last_pin a hl] with y hy h
  rw [ck,split_col a hl (outgoing_bd a.pins.state.meas l)]
  exact congrArg (· + kLength g l y) (hy h.1)


#print axioms ck_eq
#print axioms dA_mass

end Colouring.Continuum.Residual.Arms.Step
