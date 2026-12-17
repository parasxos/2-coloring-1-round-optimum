module

public import StrictMatchTrace
public import SharpLargeZone

@[expose] public section


/-! K07. Comparing upper and lower incoming masses at the free endpoint. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y z ξ : I} {p : Blocks}

open ResetData (length)
variable (a:Source g r)
include a
lemma Source.low_degree : ∀ᵐ v:Pair,endT g<v.2 → D g v.1 v.2 ≤ 1-t g := by
  filter_upwards [ae_after a.pins.last,measurePreserving_snd.quasiMeasurePreserving.ae
    (volume.ae_ne (endT g))] with v hv _ h
  rw [t,q,←length]
  apply len_ae
  filter_upwards [hv,volume.ae_ne (endT g)] with x hx hn hh
  exact lt_of_le_of_ne (α := I) (le_of_not_gt fun h' => h.not_gt ((hx h').mp hh).1) hn.symm

lemma Source.incoming : ∀ᵐ v:Pair,lowerCut g<v.1 → N g v.1 v.2 ≤ 1-t g := by
  filter_upwards [ae_before a.pins.first] with v hv h
  rw [t,q,←length]
  apply len_ae
  filter_upwards [hv,volume.ae_ne (endT g)] with x hx hn hh
  exact lt_of_le_of_ne (α := I) (le_of_not_gt fun h' => h.not_gt ((hx h').mp hh).1) hn.symm

lemma Source.full : ∀ᵐ v:Pair,N g v.1 v.2 < coreF g r → 1-t g ≤ D g v.1 v.2 := by
  filter_upwards [ae_after a.pins.state.sign,
    measurePreserving_snd.quasiMeasurePreserving.ae (ae_fwd a.low_degree)]
    with v hv hd hn
  rw [t,q,←length]
  apply len_ae
  filter_upwards [hv,hd] with z hz hz' h
  apply hz.mpr
  change N g v.1 v.2 + D g v.2 z ≤ 1-(r:ℝ)
  unfold coreF at hn
  linarith only [hn,hz' h]

variable (hl:cEdge g r<σ l)
include hl
lemma near (hp:rows g l<coreK g r) :
    ∃ z₀ : I,z₀<σ l ∧ ∀ y z:I,y<σ l → z₀<z → coreF g r < N g y z := by
  have he : ¬ Ioo (lowerCut g) (cEdge g r) ⊆ F g l := by
    intro he
    have hh := measureReal_mono (μ:=volume) he
    rw [massIoo a.qedge.le,a.edge] at hh
    change 1+(r:ℝ)-t g-q g≤rows g l at hh
    unfold coreK at hp
    linarith only [hp,hh]
  obtain ⟨x,hx,hx'⟩:=not_subset.mp he
  have hs : ∃ z∈J g l, σ l ≤ threshold g (x,z) := by
    by_contra! h
    apply hx'
    refine ⟨⟨hx.1,hx.2.trans hl⟩,?_⟩
    have hu : row (lowerCut g) (σ l) (centralTrace g l) x = ∫ _ in J g l, (1:ℝ) :=
      setIntegral_congr_fun measurableSet_Ioo (fun z hz =>
        indicator_of_mem (show (x,z)∈{p | threshold g p < σ l} from h z hz) _)
    rw [hu,setIntegral_const,smul_eq_mul,mul_one,massIoo (a.qedge.trans hl).le]
  obtain ⟨z,hz,hz'⟩:=hs
  refine ⟨z,hz.2,fun y w hy hw => ?_⟩
  have hT : g (x,y,w)=true := Bool.le_iff_imp.mp (a.pins.state.alt le_rfl le_rfl hw.le)
    (bit_of_lt a.pins.state.alt (hy.trans_le hz'))
  have he : (x:ℝ)<1+(r:ℝ)-t g:=(show (x:ℝ)<cEdge g r from hx.2).trans_eq a.edge
  exact lt_of_lt_of_le (show coreF g r<1-(x:ℝ) by unfold coreF;linarith only [he])
    (inDeg_lower a.pins.state.alt (hx.2.trans_le (cEdge g r).2.2) hT)

lemma tall (hv:coreK g r<cols g l) :
    ∃ w z₀:I,cEdge g r<w ∧ z₀<σ l ∧ ∀ z x:I,z₀<z → x<w → N g z x<coreF g r := by
  have he' : ¬ Strip.fullCols (lowerCut g) (σ l) (centralTrace g l) ⊆ Ioc (lowerCut g) (cEdge g r) := by
    intro hs
    have hh := measureReal_mono (μ:=volume) hs
    rw [measureReal_def volume (Ioc _ _),unitInterval.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (show (lowerCut g:ℝ) ≤ cEdge g r from a.qedge.le)),a.edge] at hh
    change cols g l≤1+(r:ℝ)-t g-q g at hh
    unfold coreK at hv
    linarith only [hv,hh]
  obtain ⟨w,hw,hw'⟩:=not_subset.mp he'
  obtain ⟨x,hx,hx'⟩:=exists_between hl
  have hxj:x∈J g l:=⟨a.qedge.trans hx,hx'⟩
  have ht:threshold g (x,w)<σ l:=
    row_full (i:=lowerCut g) (l:=l) (x:=w) (y:=x) (flipOuter_alt a.pins.state.alt) hw hxj
  refine ⟨w,_,lt_of_not_ge (fun h => hw' ⟨hw.1.1,h⟩),ht,fun z i hz hi => ?_⟩
  have h' : g (x,z,i) ≠ true := fun h =>
    hz.not_ge (threshold_of_bit a.pins.state.alt
      (Bool.le_iff_imp.mp (a.pins.state.alt le_rfl le_rfl hi.le) h))
  have he : 1+(r:ℝ)-t g<(x:ℝ):=a.edge.symm.trans_lt hx
  exact (N_upper a.pins.state.alt h').trans_lt (by unfold coreF;linarith only [he])

#print axioms near
#print axioms tall

end Colouring.Continuum.Residual.Arms.Step

