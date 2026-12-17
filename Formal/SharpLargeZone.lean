module

public import SharpLargeBridge
public import StrictFlatLayer

@[expose] public section


/-! A12 §5. Identify full columns and the positive interval that
will be assigned a common limiting rank. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip

variable {f g h : Rule} {e X s m l y z ξ i j r : I} (a : Endpoint f g e X s m)
  (d : Active f g l)

def Zone (g : Rule) (l r : I) := (r:ℝ) = q g+cols g l
abbrev Y (l r : I) := Ioo r (σ l)
abbrev Z (g : Rule) (r : I) := Ioo (lowerCut g) r

namespace Active
include d

lemma ht : 0 < height g l := sub_pos.mpr d.room
lemma big : u g < cols g l := by
  have hh := d.short
  rw [β,height_id] at hh
  linarith only [hh]

lemma location : ∃ r:I, Zone g l r := by
  have he : q g+cols g l < (σ l:ℝ) := by
    have hh := d.pos
    unfold β Strip.L at hh
    linarith only [hh]
  exact ⟨⟨q g+cols g l,add_nonneg (lowerCut g).2.1 measureReal_nonneg,he.le.trans (σ l).2.2⟩,rfl⟩

lemma high (hr : Zone g l r) : edge g < r := by
  have hh := d.big
  rw [u_edge] at hh
  change (edge g:ℝ)<r
  rw [show (r:ℝ)=_ from hr]
  linarith only [hh]

lemma stop (hr : Zone g l r) : r < σ l := by
  have hh := d.pos
  unfold β Strip.L at hh
  change (r:ℝ)<σ l
  unfold Zone at hr
  linarith only [hr,hh]

include a
lemma short_cut (hr : Zone g l r) : lowerCut g < r := (left_core a.term.sel).trans (d.high hr)
lemma inside (hr : Zone g l r) (hy : y ∈ Y l r) : y∈J g l :=
  ⟨(d.short_cut a hr).trans hy.1,hy.2⟩
lemma outside (hr : Zone g l r) (hz : z ∈ Z g r) : z∈J g l :=
  ⟨hz.1,hz.2.trans (d.stop hr)⟩

lemma tail : Tail g 0 l := by
  have hg := a.flat.meas
  have ha := a.flat.alt
  have hc := core_le a d.room
  have hp : rows g l < Strip.L g l := by
    rw [d.zero,height_id]; exact add_pos (upos a.term.sel) d.ht
  refine ⟨?_,missing_hole hg ha hc (missing_pos hg hc hp)⟩
  filter_upwards with y _ hy
  filter_upwards with z hz hz'
  rw [add_zero] at hz
  have he : l < outDeg g (z,y) := by
    by_contra! h
    have hs := row_location hg ha (out_support ha (i:=lowerCut g) ⟨hz,hz'⟩ hy h)
    change (z:ℝ)-q g ≤ rows g l at hs
    linarith only [hs,d.zero,hz]
  obtain ⟨w,hw,ht⟩ := cut_low he
  exact ⟨w,hw,fun x hx _ => Bool.le_iff_imp.mp (ha le_rfl le_rfl hx.le) ht⟩

set_option maxHeartbeats 650000 in
lemma not_full (hr : Zone g l r) (hj : j ∈ Y l r) : Hit g l j := by
  have hh := d.inside a hr hj
  by_contra h
  have hu : j∈Strip.fullCols (lowerCut g) (σ l) (centralTrace g l) := by
    refine ⟨hh,?_⟩
    have he : col (lowerCut g) (σ l) (centralTrace g l) j = ∫ _ in J g l, (1:ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      have ht : threshold g (x,j) < σ l := lt_of_not_ge
        (fun ht => h ⟨x,hx.1,hx.2,fun _ _ hi => bit_of_lt a.flat.alt (hi.trans_le ht)⟩)
      exact indicator_of_mem (show (x,j)∈{p | threshold g p<σ l} from ht) _
    rw [he,setIntegral_const,smul_eq_mul,mul_one,massIoo (core_le a d.room)]
  have he : (j:ℝ)-q g ≤ cols g l :=
    row_location (l:=l) (i:=lowerCut g) (x:=j) (flipOuter_meas a.flat.meas) (flipOuter_alt a.flat.alt) hu
  unfold Zone at hr
  linarith only [hr,he,show (r:ℝ)<j from hj.1]

lemma full (hr : Zone g l r) (hj : j ∈ Z g r) (hx : x∈J g l) :
    threshold g (x,j)<σ l := by
  have he : ¬ Strip.fullCols (lowerCut g) (σ l) (centralTrace g l) ⊆ Ioo (lowerCut g) j := by
    intro hs
    have ht := measureReal_mono (μ:=volume) hs
    rw [massIoo hj.1.le] at ht
    change cols g l ≤ (j:ℝ)-q g at ht
    unfold Zone at hr
    linarith only [ht,hr,show (j:ℝ)<r from hj.2]
  obtain ⟨w,hw,hw'⟩ := not_subset.mp he
  have hjw : j ≤ w := le_of_not_gt (fun h => hw' ⟨hw.1.1,h⟩)
  have hh : threshold g (x,w)<σ l :=
    row_full (i:=lowerCut g) (x:=w) (y:=x) (l:=l) (flipOuter_alt a.flat.alt) hw hx
  exact (threshold_mono a.flat.alt (show (x,j) ≤ (x,w) from ⟨le_rfl,hjw⟩)).trans_lt hh

#print axioms tail
#print axioms full
#print axioms not_full
end Active
end Colouring.Continuum.Large
