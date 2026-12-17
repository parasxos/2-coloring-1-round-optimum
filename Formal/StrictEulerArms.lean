module

public import StrictEulerDual

@[expose] public section


/-! R10. Both lower trace contacts by limits of unrestricted pair replacements on the parent. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)


abbrev P₀ (g:Rule) (l:I) := row (lowerCut g) (σ l) (incomingTrace g l)
lemma P_bd (hg:Measurable g) (l:I) : Bounded (P₀ g l) := row_bd (incoming_bd hg l) _ _

include a b c
theorem right_pair_cost :
    ∀ᵐ x:I,x∈J g l → (β g l-height g l-Large.gap g)*M g l x ≤
      (M g l x-height g l)*kLength g l x := by
  have he := ae_fwd (pair_data a b c)
  filter_upwards [ae_fwd (reverse a b c)] with x hx hx'
  obtain ⟨v,hv,ht,h₀⟩ := sample (child_gap a c.blocks).1 (hx.and he)
  have hc := out_limit a.flat.meas a.flat.alt (fun n => (hv n).2) ht x
  have hd := in_limit a.flat.meas a.flat.alt (fun n => (hv n).2) ht x
  have hu : Tendsto (fun n => errOut g h l (v n)) atTop (𝓝 0) := by
    refine error_limit (H:=J g l) measurableSet_Ioo (r:=q g) (R:=cols g l)
      (F:=fun n z => D h (v n) z) (G:=fun n z => outMiss g l (v n) z)
      (fun _ => ((Hessian.D_bd c.blocks.meas).comp (measurable_const.prodMk measurable_id)).meas)
      (fun _ _ => measureReal_nonneg) ?_ ?_
    · intro n
      filter_upwards [(h₀ n).2] with z hz hz'
      exact (hz (hv n) hz').out_lower
    intro z hz
    exact ⟨_,i_rows a.flat.meas a.flat.alt hz.2,
      before_limit (fun n => (hv n).2) ht a.flat.meas a.flat.alt z⟩
  have hi := hc.const_sub (Strip.L g l)
  have hj := le_of_tendsto_of_tendsto' (hi.const_mul (β g l-height g l-Large.gap g))
    (((hi.sub_const (height g l)).mul hd).add hu) (fun n => (h₀ n).1 hx' (hv n))
  rwa [add_zero] at hj

theorem left_pair_cost :
    ∀ᵐ y:I,y∈J g l → (α g l-height g l)*nA g l y ≤
      max (nA g l y-height g l) 0*(P₀ g l y+Large.gap g) := by
  have he := ae_rev (pair_data a b c)
  filter_upwards [ae_rev (direct a b c)] with y hy hy'
  obtain ⟨v,hv,ht,h₀⟩ := sample (child_gap a c.blocks).1 (hy.and he)
  have hc := center_limit (fun n => (hv n).2) ht a.flat.meas a.flat.alt y
  have hd := before_limit (fun n => (hv n).2) ht a.flat.meas a.flat.alt y
  have hu : Tendsto (fun n => errIn g h l (v n)) atTop (𝓝 0) := by
    refine error_limit (H:=J g l) measurableSet_Ioo (r:=q g) (R:=rows g l)
      (F:=fun n z => N h z (v n)) (G:=fun n z => inMiss g l z (v n))
      (fun _ => ((Hessian.N_bd c.blocks.meas).comp (measurable_id.prodMk measurable_const)).meas)
      (fun _ _ => measureReal_nonneg) ?_ ?_
    · intro n
      filter_upwards [(h₀ n).2] with z hz hz'
      exact (hz hz' (hv n)).inc_eq.ge
    intro z hz
    exact ⟨_,k_rows a.flat.meas a.flat.alt hz.2,
      in_limit a.flat.meas a.flat.alt (fun n => (hv n).2) ht z⟩
  have hi := hc.const_sub (Strip.L g l)
  have hj := le_of_tendsto_of_tendsto' (hi.const_mul (α g l-height g l))
    ((((hi.sub_const (height g l)).max (tendsto_const_nhds (x:=(0:ℝ)))).mul
      (hd.add_const (Large.gap g))).add hu) (fun n => (h₀ n).1 (hv n) hy')
  rwa [add_zero] at hj

#print axioms right_pair_cost
#print axioms left_pair_cost


end Colouring.Continuum.Residual.Arms
