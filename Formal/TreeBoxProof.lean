module

public import TreeBoxScalar

@[expose] public section


namespace Colouring.Sharp

open Colouring.Dyadic

namespace FirstData

structure State.Holds (s : State) (A B T : ℝ) : Prop where
  e : s.E.Holds (A+B)
  b : s.B.Holds B
  t : s.T.Holds T

variable {W Δ δ U K H C G M P Q F X Z : Box}
variable {w D d A B T γ r u k h c x y z p q : ℝ}

theorem e_holds (hm : M.Holds x) (hk : K.Holds k) (hh : H.Holds h)
    (hD : Δ.Holds D) (he : X.Holds (A+B)) (hb : Z.Holds B)
    (hk' : 0 < k) (hh' : 0 < h) (hb' : 0 ≤ B)
    (hl : (x-D*B)/h ≤ A+B) (hu : A+B ≤ (x+A*B/k)/h) :
    ((X.cap ((M+X*Z/K)/H)).raise ((M-Δ*Z)/H)).Holds (A+B) := by
  have p := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (a := A) hb') hb'
  have r := div_le_div_of_nonneg_right (add_le_add_right
      (div_le_div_of_nonneg_right p hk'.le) x) hh'.le
  exact (he.cap ((hm.add ((he.mul hb).div hk)).div hh) (hu.trans r)).raise
    ((hm.sub (hD.mul hb)).div hh) hl

theorem refine_holds {s : State} {V : Box} (a : BadContact w D d A B T γ r)
    (hw : W.Holds w) (hD : Δ.Holds D) (hd : δ.Holds d)
    (ht : X.Holds (1-d)) (hg : G.Holds γ) (hu : U.Holds (1-2*w))
    (hk : K.Holds (1-2*w+d)) (hc : C.Holds (w+D/2-d))
    (hh : H.Holds (w-D/2-d))
    (hm : M.Holds ((1-2*w-d)*(w+D/2-d)*(w-D/2-d)-d^2*(1-d)))
    (hp : P.Holds (w-D/2+B/(w-D/2-d))) (hq : Q.Holds (w+D/2+A/(w+D/2-d)))
    (hf : F.Holds (max (w-D/2+B/(w-D/2-d)) (w+D/2+A/(w+D/2-d)) /
      ((w-D/2-d)*(1-2*w+d))))
    (hhi : V.Holds (highBound (1-2*w+d) (w+D/2) (w-D/2) d
        (w-D/2+B/(w-D/2-d)) (w+D/2+A/(w+D/2-d)) A B))
    (hs : s.Holds A B T) :
    (refine W Δ δ X G U K C H M P Q F V s).Holds A B T := by
  have hb := clipB_holds a hu hD hd hs.e hs.t hs.b
  have hk' : 0 < 1-2*w+d := by
    linarith only [a.domain.2.1, a.domain.2.2.2.2.1]
  have hh' : 0 < w-D/2-d := by
    linarith only [a.domain.2.2.2.2.2.1, a.domain.2.2.2.2.2.2.1]
  have he := e_holds hm hk hh hD hs.e hb hk' hh' a.nonneg.2.1
    a.bottom.2.2.2.2 a.bottom.2.2.2.1
  have hv := secant_holds a hw hD hd ht hg he
  have hD' : Δ.Holds ((w+D/2-d)-(w-D/2-d)) := by
    convert hD using 1
    ring
  have hl := low_holds hD' hk hc hh hp hq hf he hb a.nonneg.1 a.nonneg.2.1
  have h₀ := (hs.t.raise hv le_rfl).raise (hd.mul ((hu.mul hD).sub he)) (direction_weak a)
  exact ⟨he,hb,h₀.cap (hl.top hhi) a.corners⟩

theorem notEmpty (ha : W.Holds x) : W.empty = false := by
  exact Bool.eq_false_iff.mpr ha.not_empty

theorem neither {a b : Bool} (ha : a = false) (hb : b = false) : (a || b) = false := by
  rw [ha,hb]
  rfl

end FirstData

open FirstData

set_option maxHeartbeats 600000 in
theorem first_sound {w D d A B T γ r : ℝ} {W Δ δ : Box}
    (a : BadContact w D d A B T γ r)
    (hw : W.Holds w) (hD : Δ.Holds D) (hd : δ.Holds d) :
    FirstSound (First W Δ δ) w D d A B T γ := by
  have q := (hw.add (hD.div two)).cap q_max a.domain.2.2.2.2.2.2.2
  have t := (hw.sub (hD.div two)).raise t_min a.domain.2.2.2.2.2.2.1
  have u := Box.one_holds.sub (two.mul hw)
  have k := u.add hd
  have τ := Box.one_holds.sub hd
  have c := q.sub hd
  have h := t.sub hd
  have ch := ch_holds hw hD hd c h
  have m := m_holds a hw hD hd u τ ch
  have g := gamma_holds a hd τ ch
  have hk : 0 < 1-2*w+d := by
    linarith only [a.domain.2.1, a.domain.2.2.2.2.1]
  have hh : 0 < w-D/2-d := by
    linarith only [a.domain.2.2.2.2.2.1, a.domain.2.2.2.2.2.2.1]
  have e := initialE_holds m k c h hk hh a.bottom.2.1 a.bottom.2.2.1 a.bottom.2.2.2.1
  have T₀ := (secant_holds a hw hD hd τ g e).raise
      (hd.mul ((u.mul hD).sub e)) (direction_weak a)
  have b := clipB_holds a u hD hd e T₀
    (Box.zero_holds.span e a.nonneg.2.1 (le_add_of_nonneg_left a.nonneg.1))
  have p := t.add (b.div h)
  have Q := q.add ((Box.zero_holds.span e a.nonneg.1
    (le_add_of_nonneg_right a.nonneg.2.1)).div c)
  have C := (p.top Q).div (h.mul k)
  have D₀ : Δ.Holds ((w+D/2)-(w-D/2)) := by convert hD using 1; ring
  have D₁ : Δ.Holds ((w+D/2-d)-(w-D/2-d)) := by convert hD using 1; ring
  have hi := high_holds D₀ k q t hd h p Q e ch
  have lo := low_holds D₁ k c h p Q C e b a.nonneg.1 a.nonneg.2.1
  have T₁ := T₀.cap (lo.top hi) a.corners
  have s₀ := State.Holds.mk (s := ⟨_,_,_⟩) e b T₁
  have s₁ := refine_holds a hw hD hd τ g u k c h m p Q C hi s₀
  have s₂ := refine_holds a hw hD hd τ g u k c h m p Q C hi s₁
  have β := clipB_holds a u hD hd s₂.e s₂.t s₂.b
  have m₀ := min_holds D₁ k c h p Q C s₂.e
  have C' := ((p.top Q).add m₀).div (h.mul k)
  refine ⟨?_,q,t,u,k,τ,c,h,g,s₂.e,C,C',?_,β,s₂.t⟩
  · have h₀ := neither (neither (neither (notEmpty t) (notEmpty q)) (notEmpty m)) (notEmpty g)
    have h₁ := neither (neither (neither h₀ (notEmpty T₀)) (notEmpty b)) (notEmpty T₁)
    have h₂ := neither (neither (neither h₁ (notEmpty s₁.e)) (notEmpty s₁.b)) (notEmpty s₁.t)
    have h₃ := neither (neither (neither h₂ (notEmpty s₂.e)) (notEmpty s₂.b)) (notEmpty s₂.t)
    exact neither h₃ (notEmpty β)
  · intro _ _ _ _ _ _ _ hready
    obtain ⟨hhi,hmin⟩ := Bool.and_eq_true_iff.mp hready
    exact ⟨hi.negative hhi, ((m₀.add ((Q.mul β).div (h.mul k))).below h hmin).le⟩

#print axioms first_sound

end Colouring.Sharp
