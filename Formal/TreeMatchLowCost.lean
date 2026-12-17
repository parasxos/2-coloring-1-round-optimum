module

public import TreeMatchLow

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Insert
open ZPlateau Strip
open Hessian (W N W_true W_false)
open Collapse (Bounded bbits)
variable {f:Rule} {μ:Measure I} [IsFiniteMeasure μ] {x y z:I} {A K L D m d t:ℝ} {X:Set I} {H:Set Pair}

namespace Core
variable (a:Core μ f X H L D A) (he:∀ᵐ x ∂μ,x≠z) (hd:0≤d)
include a he hd


lemma low_cell :
    (∫ p,cell (add μ z d) (low f X H z) (L+d) p ∂μ.prod μ)=
      price μ f (L-d)+L^3*d+d*(L+d)*(D*(L-D)-A) := by
  have he':∀ᵐ p ∂μ.prod μ,cell (add μ z d) (low f X H z) (L+d) p=
      cell μ f (L-d) p+L*d+L*(out μ f p-inc μ f p)+d*(L+d)*flag H p := by
    filter_upwards [a.protect,Measure.quasiMeasurePreserving_fst.ae he,
      Measure.quasiMeasurePreserving_snd.ae he] with p hp hx hy
    obtain ⟨hu,hv⟩:=a.low_old he hd hx hy
    unfold cell
    rw [hu,hv]
    by_cases h:p∈H
    · rw [(hp h).2,flag_mem h];ring
    rw [flag_off h];ring
  have hi:=cell_bd a.meas μ (L-d)
  have hc:=Bounded.const (X:=Pair) (L*d)
  have hu:=(Bounded.const L).mul ((out_bd a.meas μ).sub (inc_bd a.meas μ))
  have hv:=(Bounded.const (d*(L+d))).mul (flag_bd a.hmeas)
  have hm:(μ.prod μ).real univ = L*L := by rw [←univ_prod_univ,measureReal_prod_prod,a.size]
  rw [integral_congr_ae he',integral_add (integ ((hi.add hc).add hu) _) (integ hv _),
    integral_add (integ (hi.add hc) _) (integ hu _),integral_add (integ hi _) (integ hc _),
    integral_const,smul_eq_mul,hm,integral_const_mul,integral_const_mul,
    integral_sub (integ (out_bd a.meas μ) _) (integ (inc_bd a.meas μ) _),
    out_int a.meas,inc_int a.meas,sub_self,a.h_int]
  unfold price;ring

lemma low_line :
    (∫ y,cell (add μ z d) (low f X H z) (L+d) (z,y) ∂μ)=
      L*(L+d)^2-d*(L+d)*D-L*(D*(L-D)-A) := by
  have he':∀ᵐ y ∂μ,cell (add μ z d) (low f X H z) (L+d) (z,y)=
      (L+d)^2-d*(L+d)*flag X y-L*rowH μ H y := by
    filter_upwards [he] with y hy
    obtain ⟨hu,hv⟩:=a.low_prev he hd hy
    unfold cell;rw [hu,hv]
    by_cases h:y∈X
    · rw [flag_mem h];ring
    rw [flag_off h,a.row_zero h];ring
  have hi:=Bounded.const (X:=I) ((L+d)^2)
  have hc:=(Bounded.const (d*(L+d))).mul (flag_bd a.xmeas)
  have hu:=(Bounded.const L).mul a.row_bd
  rw [integral_congr_ae he',integral_sub (integ (hi.sub hc) _) (integ hu _),
    integral_sub (integ hi _) (integ hc _),integral_const,smul_eq_mul,a.size,
    integral_const_mul,integral_const_mul,a.x_int,a.row_int]

lemma low_cost :
    price (add μ z d) (low f X H z) (L+d)=
      price μ f (L-d)+Localize.Match.lower (L+d) d D A := by
  have he':∀ᵐ x ∂μ,cell (add μ z d) (low f X H z) (L+d) (x,z)=0 := by
    filter_upwards [he] with x hx
    rw [cell,a.low_next he hd hx,zero_mul]
  have hs:cell (add μ z d) (low f X H z) (L+d) (z,z)=L*(d+D):=by
    obtain ⟨hu,hv⟩:=a.low_same he hd
    rw [cell,hu,hv];ring
  rw [price,add_pair (cell_bd (a.low_meas z) _ _) μ z hd,a.low_cell he hd,
    integral_congr_ae he',integral_zero,a.low_line he hd,hs]
  unfold Localize.Match.lower;ring

omit he in
lemma cap {g:Rule} (b:Selected g) :
    price μ f (L-d)+Localize.Match.lower (L+d) d D A ≤
      ((3+Sharp.κ₀)/8)*(L+d)^4 := by
  obtain ⟨z,_,hz⟩:=a.spare
  have hv:=upper b (a.low_meas z) (add μ z d)
  rw [mass_add μ z hd,a.size,a.low_cost (hz.mono fun _ h=>h.ne') hd] at hv
  exact hv

end Core
#print axioms Core.cap

end Colouring.Continuum.Residual.Arms.Insert

