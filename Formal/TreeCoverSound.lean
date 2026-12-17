module

public import SharpCoverage
public import SharpCheckerProof
public import TreeBoxProof
public import Classification

@[expose] public section


/-! A verified bisection certificate precludes every unrestricted bad
contact. The partition argument works at real points, including
joint endpoints of adjacent cells. -/

namespace Colouring

open Colouring.Dyadic

namespace Sharp.Cover

variable {W Δ δ : Box} {w D d A B T γ r : ℝ}

theorem test_sound (a : BadContact w D d A B T γ r)
    (hw : W.Holds w) (hD : Δ.Holds D) (hd : δ.Holds d)
    {s j n : ℕ} (h : test W Δ δ s j n = true) : False := by
  have ha := first_sound a hw hD hd
  by_cases e : s = 0
  · rw [test,ite_eq_left e,ha.reject] at h
    contradiction
  rw [test,ite_eq_right e] at h
  obtain ⟨hr,hc⟩ := Bool.and_eq_true_iff.mp h
  exact close_sound a ha hw hD hd hr
    ((Box.nat_holds s).div (Box.ofNat_holds 1000)) (Box.nat_holds j) n hc

theorem verify_sound (a : BadContact w D d A B T γ r)
    (hw : W.Holds w) (hD : Δ.Holds D) (hd : δ.Holds d)
    {c : Cut} (h : verify W Δ δ c = true) : False := by
  induction c generalizing W Δ δ with
  | leaf s j n => exact test_sound a hw hD hd h
  | x l r hl hr =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    rcases split_holds hw with p|p
    · exact hl p hD hd h₁
    · exact hr p hD hd h₂
  | y l r hl hr =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    rcases split_holds hD with p|p
    · exact hl hw p hd h₁
    · exact hr hw p hd h₂
  | z l r hl hr =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    rcases split_holds hd with p|p
    · exact hl hw hD p h₁
    · exact hr hw hD p h₂

theorem start_holds (a : BadContact w D d A B T γ r) :
    startW.Holds w ∧ startD.Holds D ∧ startd.Holds d := by
  have hw : ((426:Box)/1000).Holds 0.426 := by
    convert (Box.ofNat_holds 426).div (Box.ofNat_holds 1000) using 1
    norm_num
  have hD : ((276:Box)/1000).Holds 0.276 := by
    convert (Box.ofNat_holds 276).div (Box.ofNat_holds 1000) using 1
    norm_num
  have hd : ((875:Box)/10000).Holds 0.0875 := by
    convert (Box.ofNat_holds 875).div (Box.ofNat_holds 10000) using 1
    norm_num
  obtain ⟨w₁,w₂,D₁,D₂,d₁,d₂,_⟩ := a.domain
  exact ⟨FirstData.t_min.span hw w₁ w₂,Box.zero_holds.span hD D₁ D₂,
    hd.span (Box.one_holds.div (Box.ofNat_holds 9)) d₁ d₂⟩

end Sharp.Cover

theorem contactCover_of_covered
    (h : Sharp.Cover.Covered Sharp.Cover.startW Sharp.Cover.startD Sharp.Cover.startd) :
    ContactCover := by
  intro w D d A B T γ r a
  obtain ⟨c,hc⟩ := h
  obtain ⟨hw,hD,hd⟩ := Sharp.Cover.start_holds a
  exact Sharp.Cover.verify_sound a hw hD hd hc

#print axioms contactCover_of_covered

end Colouring
