module

public import SharpKernelLimit
public import TreeKernelQuad

@[expose] public section


/-! A06. The full common interval and the comparison required on the two
unchanged incident sections of a spike pair. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open ZPlateau Hessian

def firstLow (f : Rule) : I := sSup {r | FlatLow f r}

def spikeTarget (f : Rule) : ℝ := min (firstLow f:ℝ) (0.303*t f)

def SpikeFloor (f g : Rule) :=
  ∀ᵐ p : I×I, lowerCut (flipOuter g) < p.1 → p.1 < lowerCut g →
    q g+0.008 < (p.2:ℝ) → (firstLow f:ℝ) ≤ (outDeg g p:ℝ) →
    (outDeg g p:ℝ) ≤ t g+0.008 →
    spikeTarget f*((outDeg g p:ℝ)-spikeTarget f/2) ≤
      (1-(inDeg g p:ℝ))*((outDeg g p:ℝ)-(firstLow f:ℝ))

namespace Endpoint
variable {f g : Rule} {e X s m : I} (a : Endpoint f g e X s m)
include a

lemma b_first : bRank f ≤ firstLow f := le_sSup a.common

theorem firstLow_flat : FlatLow f (firstLow f) := by
  let c := a.common
  have hh : firstLow f ≤ lowerCut (flipOuter f) := sSup_le fun _ h => FlatLow.leR h
  have he : ∀ᵐ i, i < firstLow f →
      upperTrace f i = lowerCut f ∧ upperTrace (flipOuter f) i = lowerCut (flipOuter f) := by
    filter_upwards [volume.ae_ne (0:I)] with i hi l
    obtain ⟨r,hr,hr'⟩ : ∃ r, FlatLow f r ∧ i < r := by
      by_contra! h
      exact l.not_ge (sSup_le fun _ hx => h _ hx)
    have hp : (0:I) < i := lt_of_le_of_ne i.2.1 hi.symm
    exact ⟨hr.trace hp hr',hr.flip.trace hp hr'⟩
  exact ⟨c.meas,c.alt,c.opt,c.pos.trans_le a.b_first,hh.trans a.active.sel.orient,
    hh,c.gap,c.cap,c.cap',he.mono fun _ h l => (h l).1,he.mono fun _ h l => (h l).2⟩

theorem firstLow_lt (hB : 0 < area (flipOuter f)) : firstLow f < lowerCut (flipOuter f) := by
  apply lt_of_le_of_ne a.firstLow_flat.leR
  intro he
  have hz : area (flipOuter f) = 0 := by
    apply integral_eq_zero_of_ae
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Iio]
    filter_upwards [a.firstLow_flat.flat',width_trace a.common.flip.meas a.common.flip.alt
      a.common.flip.opt] with i hi hi' l
    rw [hi' l,hi (lt_of_lt_of_eq l he.symm),q,sub_self]; rfl
  exact hB.ne' hz

theorem firstLow_term : FlatLow g (firstLow f) := by
  let c := a.flat
  have h := a.firstLow_flat
  refine ⟨c.meas,c.alt,c.opt,h.pos,h.leL.trans_eq a.left.symm,h.leR.trans_eq a.right.symm,
    c.gap,c.cap,c.cap',?_,?_⟩
  · filter_upwards [h.flat,a.trace] with x hx hx' l
    rw [hx',hx l,a.left]
  filter_upwards [h.flat',a.dual] with x hx hx' l
  rw [hx',hx l,a.right]

lemma term_v_bound : ∀ᵐ i, i < lowerCut (flipOuter g) →
    (upperTrace (flipOuter g) i:ℝ) < t g+0.008 := by
  filter_upwards [a.dual] with i hi l
  rw [a.right] at l
  rw [hi,a.t_eq]
  have hu := (V_upper f l).trans_lt (a.vm_cap.trans_le (min_le_left _ _))
  unfold V at hu
  linarith only [hu]

#print axioms firstLow_flat
#print axioms firstLow_lt
end Endpoint
end Colouring.Continuum
