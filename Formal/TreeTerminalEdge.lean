module

public import TreeTerminalColumn

@[expose] public section


/-! Payment at an active column by the opposite projection edge.
This theorem uses only equality almost everywhere of the traces of
the terminal representative and the original selected rule. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open ZPlateau

def upperExtra (f : Rule) : ℝ :=
  ∫ i in Iio (⟨upperCut f,upperCut_box f⟩ : I), max ((upperTrace f i:ℝ)-upperCut f) 0

namespace ProjectionEstimates
variable {f g : Rule} {e X m : I} (a : ProjectionEstimates f e X m)
include a

theorem upper_extra (hc : ∀ᵐ y : I,
    (y:ℝ) < upperCut (flipOuter f) → upperTrace (flipOuter f) y ≤ m) :
    upperExtra (flipOuter f) ≤ (bCut f-(1-(m:ℝ)))*((e:ℝ)-bCut f) := by
  let M : I := ⟨upperCut (flipOuter f),upperCut_box _⟩
  let S := Ioo (σ e) M
  let c := (m:ℝ)-(M:ℝ)
  let r := fun i : I => max ((upperTrace (flipOuter f) i:ℝ)-(M:ℝ)) 0
  have hp : 0 ≤ c := sub_nonneg.mpr a.above
  have hs : σ e ≤ M := by
    change 1-(e:ℝ) ≤ upperCut (flipOuter f)
    have h := a.proj.edge_lower
    unfold bCut at h
    linarith
  have hm : Integrable r volume :=
    (((int_unit (upperTrace_mono (flipOuter_alt a.sel.alt)).measurable.subtype_val
      (fun i => (upperTrace (flipOuter f) i).2)).sub (integrable_const _))).sup (integrable_const _)
  have he : (∫ i in Iio M, r i) ≤ ∫ i in Iio M, S.indicator (fun _ => c) i := by
    refine setIntegral_mono_on_ae hm.integrableOn
      ((integrable_const _).indicator measurableSet_Ioo).integrableOn measurableSet_Iio ?_
    filter_upwards [hc,volume.ae_ne (σ e),volume.ae_ne (lowerCut (flipOuter f))] with i hi hn ht
    intro hy
    rcases lt_or_gt_of_ne hn with h|h
    · have h₀ : (upperTrace (flipOuter f) i:ℝ) ≤ upperCut (flipOuter f) := by
        rcases lt_or_gt_of_ne ht with l|l
        · exact (a.proj.caps.2 _ l).trans (sub_le_comm.mp a.proj.orient.2.le)
        exact (a.proj.band _ l h).le
      rw [indicator_of_notMem (show i ∉ S from fun h' => h.not_ge h'.1.le)]
      exact max_le (sub_nonpos.mpr h₀) le_rfl
    rw [indicator_of_mem (show i ∈ S from ⟨h,hy⟩)]
    exact max_le (sub_le_sub_right (show (upperTrace (flipOuter f) i:ℝ) ≤ m from hi hy) _) hp
  have hh : S ⊆ Iio M := fun _ h' => h'.2
  rw [setIntegral_indicator (show MeasurableSet S from measurableSet_Ioo),
    inter_eq_self_of_subset_right hh,setIntegral_const,smul_eq_mul,massIoo hs] at he
  refine he.trans_eq ?_
  change (upperCut (flipOuter f)-(1-(e:ℝ)))*((m:ℝ)-upperCut (flipOuter f)) = _
  unfold bCut
  ring

theorem upper_V (hc : ∀ᵐ y : I,
    (y:ℝ) < upperCut (flipOuter f) → upperTrace (flipOuter f) y ≤ m)
    {y : I} (hy : y < lowerCut (flipOuter f)) :
    (upperTrace (flipOuter f) y:ℝ) ≤ 1-q f-(1-(m:ℝ)) := by
  have hp : 0 ≤ bCut f-(1-(m:ℝ)) := by
    unfold bCut
    linarith only [a.above]
  have hh : upperExtra (flipOuter f)/(q f-bCut f) ≤ bCut f-(1-(m:ℝ)) := by
    rw [div_le_iff₀ (sub_pos.mpr a.proj.orient.2)]
    exact (a.upper_extra hc).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (show (e:ℝ) ≤ q f from a.proj.edge_q.le) _) hp)
  unfold upperExtra at hh
  linarith only [a.proj.dual_edge y hy,hh]

theorem active (hg : Terminal g m)
    (hq : lowerCut g = lowerCut f) (ht : lowerCut (flipOuter g) = lowerCut (flipOuter f))
    (hr : ∀ᵐ x, upperTrace g x = upperTrace f x)
    (hv : ∀ᵐ y, upperTrace (flipOuter g) y = upperTrace (flipOuter f) y)
    (hc : ∀ᵐ y : I, (y:ℝ) < upperCut (flipOuter f) → upperTrace (flipOuter f) y ≤ m) :
    ∀ᵐ i : I, i < σ m →
      (upperTrace f i:ℝ) ≤ upperCut f ∧
      (lowerCut f < upperTrace f i → q f+(1-(m:ℝ)) < (upperTrace f i:ℝ)) := by
  have hl : upperCut g = upperCut f := measureReal_congr (hr.mono fun _ h => by simp [h])
  have ht' : t g = t f := by unfold t q; rw [ht]
  have hq' : q g = q f := by unfold q; rw [hq]
  have ha : upperCut g < 1-t g := by
    rw [hl,ht']
    have hh := a.proj.orient.1
    unfold aCut at hh
    linarith only [hh]
  have hu : ∀ᵐ y : I, y < lowerCut (flipOuter g) →
      (upperTrace (flipOuter g) y:ℝ) ≤ 1-q g-(1-(m:ℝ)) := by
    filter_upwards [hv] with y hy
    rw [ht,hy,hq']
    exact a.upper_V hc
  filter_upwards [hr,hg.active_width ha hu] with i hi hh
  rw [← hi,← hl,← hq,← hq']
  intro he
  exact ⟨hg.active_ceiling ha he,hh he⟩

#print axioms upper_V
#print axioms active
end ProjectionEstimates
end Colouring.Continuum
