module

public import StrictIntervalFinal
public import LargeRaise

@[expose] public section


/-! R11. A competing partition of any positive integer size built by successive exact shell replacements. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)


lemma trial_before (g h: Rule) (d r:I) : score g (trial g h d r) d = score g h d := by
  have he : piece g (trial g h d r) d = piece g h d := by
    ext v
    by_cases hm : v ∈ cell g d
    · have ht : trial g h d r v = h v := by
        simp [trial,show v ∉ ringSet g d r from fun e => e.2 hm]
      simp only [piece,event,mem_inter_iff,mem_compl_iff,mem_setOf_eq,ht]
    exact iff_of_false (fun he => hm he.2) (fun he => hm he.2)
  rw [score,score,he]

include a b
lemma redivide (hl : edge g≤σ l) (N:ℕ) {z:ℝ} (hz:0<z) (hr:(r:ℝ)=1-(l:ℝ)+N*z) :
    ∃ k:Rule, Measurable k ∧ changesWithin g g k 1 ∧
      (∀ᵐ v : T, lowerCut (flipOuter g)<v.1 → gate g v.2.1 v.2.2 → k v = true) ∧
      score g k r = score g g (σ l) + (prim f g r - prim f g (σ l)) + (N:ℝ)*z^2*
      ((u g*(q g-t g)-area f)/2-u g*z/3) := by
  induction N generalizing r with
  | zero =>
    have he : r=σ l := Subtype.ext (by simpa using hr)
    refine ⟨g,a.flat.meas,Eventually.of_forall fun _ h => (h rfl).elim,entry a b (Base.initial a),?_⟩
    rw [he];simp
  | succ N ih =>
    push_cast at hr
    have hg : (σ l:ℝ) ≤ r-z := by
      rw [unitInterval.coe_symm_eq,hr]
      linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) hz.le]
    let d:I := ⟨r-z,(σ l).2.1.trans hg,(sub_le_self _ hz.le).trans r.2.2⟩
    have hd : edge g≤d := hl.trans hg
    have hd' : d<r := sub_lt_self _ hz
    obtain ⟨k,hk,hc,he,hs⟩ := ih (r:=d) (show (r:ℝ)-z=_ by linarith only [hr])
    have hm := trial_meas a.flat.alt hk d r
    have ht : ∀ᵐ v:T, lowerCut (flipOuter g)<v.1 → gate g v.2.1 v.2.2 →
        trial g k d r v = true := by
      filter_upwards [he,trial_entry a b (Base.initial a) hd r] with v hv hv' hx hy
      by_cases hh : v ∈ ringSet g d r
      · simpa only [trial,if_pos hh] using hv' hx hy
      simpa only [trial,if_neg hh] using hv hx hy
    refine ⟨trial g k d r,hm,?_,ht,?_⟩
    · filter_upwards [hc,trial_support a b (Base.initial a) hd r] with v hv hv' hx
      by_cases hh : v ∈ ringSet g d r
      · obtain ⟨hx,hy,hz,hxy⟩ := hv' (by simpa only [trial,if_pos hh] using hx)
        exact ⟨⟨hx.1,hx.2.trans_le r.2.2⟩,⟨hy.1,hy.2.trans_le r.2.2⟩,
          ⟨hz.1,hz.2.trans_le r.2.2⟩,hxy⟩
      exact hv (by simpa only [trial,if_neg hh] using hx)
    have hv := slab_score_of a b hm hd hd' ht (trial_single a hd hd' k)
    rw [trial_before,hs,show (r:ℝ)-d=z from sub_sub_cancel _ _] at hv
    push_cast
    linarith only [hv]

#print axioms redivide


end Colouring.Continuum.Residual
