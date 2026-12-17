module

public import StrictResetIn
public import StrictResetOrdered

@[expose] public section


/-! A09. Local conditions in original ranks. The width 0.008 is a
common strict upper bound on the two one-sided trace excesses. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian ResetData
variable {f g h : Rule} {e X s m l i j : I} {p : Blocks}

structure Zone (f g : Rule) (l : I) : Prop where
  fr : Frame (t g-l) (u g) (q g-t g) (rm f) (vm f)
  room : (l:ℝ) < firstLow f
  low : (firstLow f:ℝ) ≤ t g
  less : t g < q g
  head : q g+0.008 < 1-t g
  clean : q g+0.008 < 1-q g
  top : t g+0.008 < 1

theorem reset_zone (a : Endpoint f g e X s m) (b : Prefix f g h l p)
    (hB : 0 < area (flipOuter f)) (hl : (l:ℝ)<spikeTarget f) : Zone f g l := by
  obtain ⟨hl,ht⟩ := lt_min_iff.mp hl
  have he := window a b hB ht
  rw [← a.t_eq,← a.q_eq,← a.u_eq] at he
  have hu := he.ul
  have hk := he.kap
  unfold u at hu hk
  exact ⟨he,hl,a.firstLow_term.leR,sub_pos.mp he.dp,by linarith only [hu],
    by linarith only [hk],by linarith only [hu,show 0≤q g from (lowerCut _).2.1]⟩

namespace Zone
variable (z : Zone f g l)
include z

lemma deep : q g+0.008 < (σ l:ℝ) := by
  change _ < 1-(l:ℝ)
  linarith only [z.low,z.room,z.head]

lemma strict : σ (lowerCut (flipOuter g)) < σ l :=
  unitInterval.symm_lt_symm.mpr (z.room.trans_le z.low)

lemma less' : lowerCut g < σ (lowerCut (flipOuter g)) :=
  show q g < 1-t g from by linarith only [z.head]

lemma last : t g+vm f < q g := by
  linarith only [z.fr.half,z.less]

end Zone

def Covered (h : Rule) (q w i : I) :=
  ∀ᵐ x:I, q<x → x<w → 1-(q:ℝ)-0.008 ≤ N h x i

structure Entry (f g h : Rule) (l i j : I) : Prop where
  same : ∀ᵐ x:I, x<σ l → h (x,i,j) = g (x,i,j)
  free : ∀ᵐ x:I, (σ l<x → h (x,i,j) = true) ∧ (h (x,i,j) = true → lowerCut g<x)
  low : ∀ w:I, w ≤ σ l → Covered h (lowerCut g) w i →
    (σ l:ℝ)-w < 0.001*(N h i j-l) → D h i j<t g
  clean : D h i j<t g → ∀ᵐ x:I, q g+0.008 < (x:ℝ) → h (x,i,j)=true
  full : D h i j<(firstLow f:ℝ) → ∀ᵐ x:I, lowerCut g<x → h (x,i,j)=true
  rows : ∀ᵐ z:I, z<σ l → h (i,j,z) = g (i,j,z)
  zeros : ∀ᵐ z:I, z<lowerCut (flipOuter g) → h (i,j,z)≠true

lemma direct_low (z : Zone f g l) (hg : Measurable h)
    (hi : ∀ᵐ x:I, (σ l<x → h (x,i,j) = true) ∧ (h (x,i,j) = true → lowerCut g<x))
    (ho : ∀ᵐ z:I, h (i,j,z) = true → lowerCut (flipOuter g)<z)
    (hd : ∀ᵐ x:I, t g+vm f<(x:ℝ) → D h j x ≤ 1-t g)
    {r : I} (hr : (r:ℝ) = t g+0.008)
    (hp : pay h i j (Ioi (σ l)) (filled h r i j) ≤ pay h i j (inc h i j) (outSet h i j))
    (w : I) (hw : w≤σ l) (hn : Covered h (lowerCut g) w i)
    (he : (σ l:ℝ)-w < 0.001*(N h i j-l)) :
    D h i j<t g := by
  have hv : ∀ᵐ x:I, r<x → D h j x ≤ 1-t g := by
    filter_upwards [hd] with x hx h'
    exact hx (by linarith only [z.fr.small,z.fr.rp,hr,show (r:ℝ)<x from h'])
  have hh := fill_cost hg hw hi hn ho hv hr hp
  rw [show (σ l:ℝ)=1-(l:ℝ) from rfl,sub_sub_cancel] at hh
  have h₁ : (l:ℝ)≤N h i j := by
    have hu : volume.real (Ioi (σ l)) ≤ N h i j :=
      len_ae (show Ioi (σ l) ≤ᵐ[volume] inc h i j from hi.mono fun _ hx => hx.1)
    rwa [length,show (σ l:ℝ)=1-(l:ℝ) from rfl,sub_sub_cancel] at hu
  have h₂ : N h i j ≤ 1-q g := by
    have hu : N h i j ≤ volume.real (Ioi (lowerCut g)) :=
      len_ae (show inc h i j ≤ᵐ[volume] Ioi (lowerCut g) from hi.mono fun _ hx => hx.2)
    rwa [length] at hu
  exact low_degree z.fr h₁ (by unfold u;linarith only [h₂]) (by unfold u;ring) he hh

#print axioms direct_low
end Colouring.Continuum.Strip
