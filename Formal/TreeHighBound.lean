module

public import SharpCorners

@[expose] public section


/-! Revised direction test, alt-delta §2. High corner estimate.
Keep the two different denominators through the product bound. -/

noncomputable section
namespace Colouring.Sharp

def highBound (K q t d P Q A B : ℝ) : ℝ :=
  let D := q-t
  let c := q-d
  let h := t-d
  let E := A+B
  K*(D^2/4-c*h/2+K^2*(d+E/(2*h))^2/((K+t)*(K+q))) + max P Q*E

private lemma prod_bound {K q t d A B h c P Q : ℝ}
    (hk : 0 < K) (hd : 0 ≤ d) (ht : d < t) (hqt : t ≤ q)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (eh : h = t-d) (ec : c = q-d) (eP : P = t+B/h) (eQ : Q = q+A/c) :
    (P*(K+h)/(K+P)-h)*(Q*(K+c)/(K+Q)-c) ≤
      K^2*(d+(A+B)/(2*h))^2/((K+t)*(K+q)) := by
  have hh : 0 < h := by linarith only [ht,eh]
  have hc : h ≤ c := by linarith only [hqt,eh,ec]
  have hb : 0 ≤ B/h := div_nonneg hB hh.le
  have ha : 0 ≤ A/c := div_nonneg hA (hh.le.trans hc)
  have ht' := hd.trans_lt ht
  have hq := ht'.trans_le hqt
  have hP : t ≤ P := by linarith only [hb,eP]
  have hQ : q ≤ Q := by linarith only [ha,eQ]
  have hkP := add_pos hk (ht'.trans_le hP)
  have hkQ := add_pos hk (hq.trans_le hQ)
  have e : (P*(K+h)/(K+P)-h)*(Q*(K+c)/(K+Q)-c) =
      K^2*((d+B/h)*(d+A/c))/((K+P)*(K+Q)) := by
    rw [show d+B/h = P-h by linarith only [eP,eh],
        show d+A/c = Q-c by linarith only [eQ,ec]]
    field_simp
    ring
  have he : (d+B/h)*(d+A/c) ≤ (d+(A+B)/(2*h))^2 := by
    have e' : d+(A+B)/(2*h) = ((d+B/h)+(d+A/h))/2 := by ring
    rw [e']
    have hw := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hA hh hc) (add_nonneg hd hb)
    linarith only [hw,sq_nonneg ((d+B/h)-(d+A/h))]
  rw [e]
  exact div_le_div₀ (mul_nonneg (sq_nonneg K) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left he (sq_nonneg K))
    (mul_pos (add_pos hk ht') (add_pos hk hq))
    (mul_le_mul (add_le_add_right hP _) (add_le_add_right hQ _)
      (add_pos hk hq).le hkP.le)

theorem high_bounds {K q t d A B : ℝ}
    (hk : 0 < K) (hd : 0 ≤ d) (ht : d < t) (hqt : t ≤ q)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    let h := t-d
    let c := q-d
    let P := t+B/h
    let Q := q+A/c
    K*highCorner c h P Q (A/(c*K)) (B/(h*K)) (P*(K+h)/(K+P)) (Q*(K+c)/(K+Q)) ≤
      highBound K q t d P Q A B := by
  intro h c P Q
  have hh : 0 < h := sub_pos.mpr ht
  have hc : 0 < c := sub_pos.mpr (ht.trans_le hqt)
  have he := prod_bound hk hd ht hqt hA hB (h:=h) (c:=c) (P:=P) (Q:=Q) rfl rfl rfl rfl
  have l : K*(c*P*(A/(c*K))) = P*A := by field_simp
  have r : K*(h*Q*(B/(h*K))) = Q*B := by field_simp
  unfold highCorner highBound
  rw [show c-h = q-t by unfold c h; ring]
  change _ ≤ K*((q-t)^2/4-c*h/2+K^2*(d+(A+B)/(2*h))^2/((K+t)*(K+q))) + max P Q*(A+B)
  linarith only [mul_le_mul_of_nonneg_left he hk.le,l,r,
    mul_le_mul_of_nonneg_right (le_max_left P Q) hA,
    mul_le_mul_of_nonneg_right (le_max_right P Q) hB]

#print axioms high_bounds
end Colouring.Sharp
