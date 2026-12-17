module

public import SharpSpikeSound
public import SharpSpikeCert

@[expose] public section


/-! A05. Every step preserves the same candidate real tuple,
then a closed dyadic cover rejects all remaining cases. -/

namespace Colouring.Sharp.SpikeCheck
open Colouring.Dyadic Box

structure Encloses (a : Ranges) (D b R : ℝ) : Prop where
  D : a.D.Holds D
  b : a.b.Holds b
  R : a.R.Holds R

variable {T G Δ B U Y : Box} {t g j v q u D b R d A B' : ℝ}
  (h : Fine t g j v q u D b R d A B')

include h

theorem hRank : rank.Holds v := vlo.span vhi h.vl.le h.vh.le

theorem hD (ht : T.Holds t) (hd : Δ.Holds D) : (uB T Δ).Holds u ∧ (qB T Δ).Holds q := by
  constructor
  · rw [uB,h.ut]
    exact ((one_holds.sub (two.mul ht)).sub hd).raise ulo (h.um.trans_eq h.ut).le
  rw [qB,h.qt]
  exact (ht.add hd).cap qmax (h.qt.symm.trans_lt h.qm).le

theorem hChoice (hg : G.Holds g) (hr : Y.Holds R) : (choice G Y).Holds j := by
  unfold choice
  split
  next he => rw [h.test (hr.below hg he)]; exact zero_holds
  exact zero_holds.span one_holds h.jl h.jh

theorem hInit (ht : T.Holds t) : Encloses (init T) D b R := by
  have he : b ≤ (1-t)*0.008/0.254 := h.b0.trans
    (div_le_div_of_nonneg_left (mul_nonneg (by linarith only [h.th,h.vh]) (by norm_num))
      (by norm_num) h.um.le)
  exact ⟨(gap.span gapHi h.dl.le h.dh.le).cap (two.mul ((hRank h).sub ht)) h.dx,
    zero_holds.span (((one_holds.sub ht).mul vmax).div ulo) h.bp.le he,
    zero_holds.span (one_holds.div two) h.rl h.rh.le⟩

theorem hTick (ht : T.Holds t) (hg : G.Holds g) {a : Ranges} (ha : Encloses a D b R) :
    Encloses (tick T G a) D b R := by
  obtain ⟨hu,hq⟩ := hD h ht ha.D
  have hj := hChoice h hg ha.R
  have hr := ha.R.cap
    (((((four.mul ((three.mul (ht.add ha.b)).sub one_holds)).mul hu).mul hq).mul
      (one_holds.sub (hg.mul (one_holds.sub hj)))).div (ht.sub ha.b).sq) h.rv
  have hb := ha.b.cap ((((one_holds.sub ht).mul hr).mul ha.D).div hu) h.br
  refine ⟨?_,hb,hr⟩
  dsimp only [tick]
  split
  next he =>
    have hh := den_sound ht hb hu ha.D hr
    have hl := (le_div_iff₀ (hh.pos he)).mpr h.dn
    exact ha.D.cap (((F_sound ht (hRank h)).div hh).mul ((hRank h).sub ht))
      (h.dd.trans_le (mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr h.th.le)))
  exact ha.D

theorem hIter (ht : T.Holds t) (hg : G.Holds g) (n : ℕ) :
    Encloses (iterate T G n) D b R := by
  induction n with
  | zero => exact hInit h ht
  | succ n ih => exact hTick h ht hg ih

theorem hFinal (ht : T.Holds t) (hg : G.Holds g) {a : Ranges} (ha : Encloses a D b R)
    (he : finalCheck T G a) : False := by
  simp only [finalCheck,Bool.or_eq_true,Bool.and_eq_true] at he
  rcases he with he|⟨hp,he⟩
  · exact ha.D.not_empty he
  obtain ⟨hu,hq⟩ := hD h ht ha.D
  have hj := hChoice h hg ha.R
  have hh := den_sound ht ha.b hu ha.D ha.R
  have hf := F_sound ht (hRank h)
  have hd := zero_holds.span (hf.div hh) h.dp.le ((le_div_iff₀ (hh.pos hp)).mpr h.dn)
  have hA := zero_holds.span (hf.div ht) h.ap h.ah
  have hB := zero_holds.span ((ht.mul hd).mul ha.R) h.Bp h.Bh
  have hc := cost_sound ht hq hu ha.D hg hj hd hA hB
  have hl := (curv_sound ht).mul ((one_holds.sub (hg.mul hd)).top zero_holds).sq
  exact (hc.below hl he).not_ge h.cost

theorem hCheck (ht : T.Holds t) (hg : G.Holds g) (n : ℕ) (he : check T G n) : False := by
  induction n generalizing T G with
  | zero => exact hFinal h ht hg (hIter h ht hg 5) he
  | succ n ih =>
    rw [check] at he
    split at he
    next ht' => exact hFinal h ht hg (hIter h ht hg 5) ht'
    split at he
    · obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp he
      rcases Cover.split_holds ht with ht|ht
      · exact ih ht hg hl
      exact ih ht hg hr
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp he
    rcases Cover.split_holds hg with hg|hg
    · exact ih ht hg hl
    exact ih ht hg hr

theorem impossible : False :=
  hCheck h (T:=startT) (G:=startG) (third.span vhi h.tl.le (h.th.trans h.vh).le)
    (zero_holds.span one_holds h.gl h.gh) 18 certified

#print axioms impossible
end Colouring.Sharp.SpikeCheck
