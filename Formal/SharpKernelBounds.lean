module

public import SharpKernelTransfer

@[expose] public section


/-! Initial scalar bounds and uniform row-cost estimates for the
mixed-discriminant argument. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Endpoint

open ZPlateau Hessian
variable {f g : Rule} {e X s m : I} (a : Endpoint f g e X s m)
include a

theorem scalar :
    1/3 < t f+bCut f ∧ t f+bCut f < 0.419 ∧ 0.254 < q f-bCut f ∧
    q f-bCut f < 0.419 ∧ 4*hessianCost f < 0.092 ∧ upperCut f-q f < 0.118*u f := by
  have d := a.active.proj.budgets a.active.sel
  have hw := add_pos d.tp d.bpo
  have hz := sub_pos.mpr d.bq
  have he : 0.03536 < u f*(t f+bCut f)*(q f-bCut f) := d.kv.trans_le d.charge
  have hh := Sharp.product_component hw hz d.up (by linarith only [d.sum])
    (by linarith only [he])
  have hi := Sharp.product_component hz d.up hw (by linarith only [d.sum])
    (by linarith only [he])
  have h₀ : (0:ℝ)<s := a.init.pos
  have h₁ : (s:ℝ) ≤ 1 := s.2.2
  have hw' : 1/3 < t f+bCut f := by
    linarith only [a.bound,mul_pos (mul_pos hw h₀) (show 0 < 2-(s:ℝ) by linarith only [h₁])]
  refine ⟨hw',hh.2,hi.1,hi.2,?_,?_⟩
  · have hk : j f+H f ≤ (t f+bCut f)*endGain f := a.active.proj.total_tail
    have hg : 0 < endGain f := pos_of_mul_pos_right
      ((lt_trans (by norm_num) d.kv).trans_le hk) hw.le
    have hk' : j f+H f ≤ 1/27 := a.active.sel.identity.trans_le
      (a.active.sel.cuts.1.trans a.active.sel.cuts.2.1)
    unfold hessianCost
    linarith only [hk,hk',mul_lt_mul_of_pos_right hh.2 hg]
  · have hp := d.gap
    rw [aCut,sub_sub_cancel] at hp
    apply lt_of_mul_lt_mul_right _ hz.le
    linarith only [hp,d.area_cap,mul_lt_mul_of_pos_right d.qgap d.up,mul_pos d.qp d.up]

theorem row_left : ∀ᵐ x, x<lowerCut (flipOuter g) → rowCost g x ≤ 0.022*V g x := by
  have he : area g / u g ≤ 0.022 := by
    rw [a.area_left,a.u_eq,div_le_iff₀ (upos a.active.sel)]
    linarith only [a.active.leftArea,mul_lt_mul_of_pos_right a.trim.2.1 (upos a.active.sel),
      upos a.active.sel]
  filter_upwards [volume.ae_ne (0:I)] with x hx hl
  have hx' : 0 < x := lt_of_le_of_ne x.2.1 hx.symm
  exact (rowCost_le a.flat.meas a.flat.alt a.flat.opt (upos a.term.sel)
    (Eventually.of_forall a.flat.cap) hx' (a.flat.cap' x hl)).trans
    (mul_le_mul_of_nonneg_right he (V_pos _ hx'))

theorem row_right : ∀ᵐ x, x<lowerCut (flipOuter g) →
    rowCost (flipOuter g) x ≤ 0.022*V (flipOuter g) x := by
  have hu : u (flipOuter g) = u g := sub_right_comm _ _ _
  have he : area (flipOuter g) / u (flipOuter g) ≤ 0.022 := by
    rw [a.area_right,hu,a.u_eq,div_le_iff₀ (upos a.active.sel)]
    linarith only [(le_div_iff₀ (by norm_num : (0:ℝ)<0.88)).mp a.active.rightArea,mul_lt_mul_of_pos_left a.scalar.2.1 (upos a.active.sel),
      upos a.active.sel]
  filter_upwards [volume.ae_ne (0:I)] with x hx hl
  have hx' : 0 < x := lt_of_le_of_ne x.2.1 hx.symm
  exact (rowCost_le a.flat.flip.meas a.flat.flip.alt a.flat.flip.opt
    (hu.symm ▸ upos a.term.sel) (Eventually.of_forall a.flat.cap') hx'
    (a.flat.cap x (lt_of_lt_of_le hl a.term.sel.orient))).trans
      (mul_le_mul_of_nonneg_right he (V_pos _ hx'))

theorem coarse (hm : highMixed g s m) {x y : I}
    (hx : x < lowerCut (flipOuter f)) (hy : y < lowerCut (flipOuter f)) :
    ∃ r v : ℝ, 0 ≤ r ∧ 0 ≤ v ∧ V (flipOuter f) x ≤ r ∧ V f y ≤ v ∧
      max (0.228*v+0.311*r-0.42*(upperCut f-q f)) 0 ^ 2 ≤ 0.092*(r*v+0.022*v+0.022*r) := by
  obtain ⟨r,v,hr,hv,hr',hv',he⟩ := a.interval hm a.row_left a.row_right hx hy
  obtain ⟨hw,hw',hz,_,hc,_⟩ := a.scalar
  have hp : 0 ≤ upperCut f-q f := sub_nonneg.mpr (upper_cut_ge a.active.sel.meas
    a.active.sel.alt a.active.sel.min)
  refine ⟨r,v,hr,hv,hr',hv',le_trans ?_ (he.trans (mul_le_mul_of_nonneg_right hc.le
    (by positivity)))⟩
  refine pow_le_pow_left₀ (le_max_right _ _) (max_le_max ?_ le_rfl) _
  linarith only [mul_le_mul_of_nonneg_right hw.le hr,mul_le_mul_of_nonneg_right hz.le hv,
    mul_le_mul_of_nonneg_right hw'.le hp,hr,hv,hp]

theorem V_cap (hm : highMixed g s m) {y : I} (hy : y < lowerCut (flipOuter f)) :
    V f y ≤ u f-(upperCut f-q f) := by
  obtain ⟨r,v,hr,hv,_,hv',he⟩ := a.coarse hm hy hy
  have hp := a.scalar.2.2.2.2.2
  have hu := a.active.sel.cuts.2.2.1
  by_contra! h
  have hh : 0.22 < v := by linarith only [hp,hu,h,hv']
  have hb : 0.42*(upperCut f-q f) ≤ 0.057*v := by linarith only [hp,hu,h,hv']
  have hl : 0.171*v+0.311*r ≤ max (0.228*v+0.311*r-0.42*(upperCut f-q f)) 0 :=
    (show 0.171*v+0.311*r ≤ _ by linarith only [hb]).trans (le_max_left _ _)
  have he' := (pow_le_pow_left₀ (by positivity) hl 2).trans he
  linarith only [he',mul_lt_mul_of_pos_right hh (show 0 < v by linarith only [hh]),
    mul_le_mul_of_nonneg_right hh.le hr,sq_nonneg r,hr,hh]

theorem first_cut (hm : highMixed g s m) : upperCut f=q f := by
  have he : ∀ᵐ y : I, y < lowerCut (flipOuter g) →
      (upperTrace (flipOuter g) y:ℝ) ≤ 1-q g-(upperCut f-q f) := by
    filter_upwards [a.dual] with y hy hl
    rw [a.right] at hl
    rw [hy,a.q_eq]
    have hv := a.V_cap hm hl
    unfold V u at hv
    linarith only [hv]
  have hu : upperCut g < 1-t g := by
    rw [a.upper,a.t_eq]
    exact lt_sub_comm.mp a.active.proj.orient.1
  have hb : σ m=bRank f := by rw [a.top];rfl
  have h₀ := a.term.active_width hu he
  rw [hb] at h₀
  apply a.crit
  filter_upwards [h₀,a.trace,volume.ae_ne (0:I)] with x hx hr hn hl
  have hh := hx hl
  rw [a.left,hr,a.q_eq] at hh
  exact le_antisymm (le_of_not_gt (fun h => (hh h).not_ge (by
    linarith only [a.active.proj.r_before a.active.sel x hl])))
    (lowerCut_le_upperTrace _ (lt_of_le_of_ne x.2.1 hn.symm))

#print axioms first_cut
end Colouring.Continuum.Endpoint
