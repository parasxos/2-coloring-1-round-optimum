module

public import SharpSpikeProof

@[expose] public section


/-! A05. Pass from unscaled data to the real tuple tested by the cover.
Only the gap and the distance to the binary rank are used as divisors. -/

namespace Colouring.Sharp.Spike

private theorem scale_cost {t q u D g j d A B v x : ℝ} (hx : 0 < x)
    (hx' : x=v-t) (hd : d*x=D)
    (hc : spikeCurv t*(max (v-(t+g*D)) 0)^2 ≤ 
      (1+q/u+D/t)*A*B + (j*q^2/u+q*D/t)*(g*D)*B+
      (q^2/2+(1-2*t)^2/128+D^2)*(g*D)^2+(g*D)*(D-g*D)*q*t) :
    spikeCurv t*(max (1-g*d) 0)^2 ≤ spikeCost t q u D g j d (A/x) (B/x) := by
  have he : (1-g*d)*x=v-(t+g*D) := by rw [sub_mul,one_mul,mul_assoc,hd,hx'];ring
  have hm : max (v-(t+g*D)) 0 = max (1-g*d) 0*x := by
    rw [← he]
    rcases le_total (1-g*d) 0 with h|h
    · rw [max_eq_right h,max_eq_right (mul_nonpos_of_nonpos_of_nonneg h hx.le),zero_mul]
    rw [max_eq_left h,max_eq_left (mul_nonneg h hx.le)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hx)
  rw [mul_assoc,← mul_pow,← hm]
  refine hc.trans_eq ?_
  unfold spikeCost
  rw [← hd]
  field_simp [hx.ne']

theorem exclude {t b w z u A B C D L V : ℝ} (h : Spike t b w z u A B C D L V)
    {v E g j : ℝ} (hvl : 0.37230 < v) (hvh : v < 0.37269) (hd : 0.003 < D) (hm : D ≤ 2*(v-t))
    (hκ : v^2*(1-2*v) ≤ w*z*u-w*A-(z-L)*B)
    (hE : 0 ≤ E) (hev : E ≤ V) (heB : 0.4*t*E ≤ B) (he : u*D-u*E-D*V ≤ A)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (hj : 0 ≤ j) (hj' : j ≤ 1)
    (htest : V/D < g → j=0) (hL : L ≤ D*(1-g*(1-j)))
    (hcost : spikeCurv t*(max (v-(t+g*D)) 0)^2 ≤ 
      (1+(t+D)/u+D/t)*A*B + (j*(t+D)^2/u+(t+D)*D/t)*(g*D)*B+
      ((t+D)^2/2+(1-2*t)^2/128+D^2)*(g*D)^2+(g*D)*(D-g*D)*(t+D)*t) : False := by
  have hx : 0 < v-t := by linarith only [hm,hd]
  have dp := h.budget.gap
  have hx' := div_mul_cancel₀ D hx.ne'
  have hr := div_mul_cancel₀ V dp.ne'
  apply SpikeCheck.impossible (t:=t) (g:=g) (j:=j) (v:=v) (q:=t+D) (u:=u) (D:=D) (b:=b)
    (R:=V/D) (d:=D/(v-t)) (A:=A/(v-t)) (B':=B/(v-t))
  refine ⟨h.t_lower,sub_pos.mp hx,hvl,hvh,hg,hg',hj,hj',htest,h.budget.ulo,h.total,rfl,h.q_upper,
    hd,h.D_cap,hm,h.bp,?_,?_,div_nonneg h.vp dp.le,?_,h.rate_fine hL,div_pos dp hx,hx'.symm,
    ?_,div_nonneg h.Ap hx.le,?_,div_nonneg h.Bp hx.le,?_,scale_cost hx rfl hx' hcost⟩
  · rw [le_div_iff₀ h.up,mul_comm b]
    exact h.failB.trans (mul_le_mul_of_nonneg_left h.vu.le (by linarith only [hvh,hx]))
  · rw [le_div_iff₀ h.up,mul_comm b,mul_assoc,hr]
    exact h.failB
  · rw [div_lt_iff₀ dp]
    linarith only [h.vh]
  · rw [div_mul_eq_mul_div,div_le_iff₀ hx]
    exact h.den_fine hκ hE hev heB he
  · rw [div_le_div_iff₀ hx (by linarith only [h.tp] : 0<t)]
    exact h.area_fine hκ
  · rw [div_le_iff₀ hx,mul_right_comm,mul_assoc t,hx',mul_assoc,mul_comm D,hr]
    exact h.cap

#print axioms exclude
end Colouring.Sharp.Spike
