module

public import StrictResidualFrame
public import SharpResidualScalar
public import SharpLargeExclusion

@[expose] public section


/-! R09. Actual stopping prefix with every sharp cut and cubic comparison in original units. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (hl : edge g<σ l)


include a b
theorem frame (ha : area f=0) (hd : q g - t g ≤ 0.08) :
    ∃ (h : Rule) (l : I) (p : Blocks) (n : ℕ), Frame f g h l p n := by
  obtain ⟨h,l,p,n,c,_,hn,h₀,hp⟩ := CrossStrip.stop a b hd ha
  have hl : edge g<σ l := unitInterval.symm_lt_symm.mpr h₀
  have hh : 0<height g l := sub_pos.mpr hl
  obtain ⟨hu₁,hu₂⟩ := u_range a
  have hw := spanned a b ha
  have h₁ : 0<Large.gap g := lt_trans (show 0<bCut f from a.active.bpos) hw
  have hd' : Large.gap g ≤ 0.08 := hd
  have h₂ : 3*Large.gap g<u g := by linarith only [hu₁,hd']
  have h₃ : Large.gap g≤u g := by linarith only [h₁,h₂]
  have hs := shell_floor a b hl ha c
  have hs' := (target_pos a b ha).trans_le hs
  have hα := active_alpha a b hl ha h₃ hs'
  have hβ := beta_gt a b hl ha h₃ hp hs'
  obtain ⟨hm,hv,hb,hx,he⟩ := shell_scalar hα hβ h₁ h₂.le hh hs'
    (shell_bound a b hl ha h₃ hp hs') (longer a b hl ha h₃ hp hs')
  have hz : height g l = t g - (n:ℝ)*bCut f := by
    change 1-(l:ℝ)-(1-t g) = _
    rw [hn];ring
  have hc := shell_count (show 0.251<t g from by rw [a.t_eq];exact a.trim.1)
    (show u g<0.42 from by linarith only [hu₂]) hw h₁ hd' hz hx
  exact ⟨h,l,p,n,c,ha,hd',h₂,hw,hh,hx,hc,hn,hp,hα,hb,he,hv,target_pos a b ha,hs,hm,
    shell_cube hα hb hv hm⟩

theorem residual (ha : area f=0) :
    ∃ (h : Rule) (l : I) (p : Blocks) (n : ℕ), Frame f g h l p n := by
  apply frame a b ha
  rw [a.q_eq,a.t_eq]
  exact no_large_gap a b

#print axioms frame
#print axioms residual


end Colouring.Continuum.Residual
