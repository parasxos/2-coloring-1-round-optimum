module

public import StrictFrame

@[expose] public section


/-!
Two separated shells cannot both be close to the extremal count.
Only two opposite corners of a box are needed. Their middle windows
are comparable, so there is no need to estimate the density of each sign.
-/
namespace Colouring.Strict
variable {n k : ℕ} {f : Rule n} {l t : Fin n}

def mirror (f : Rule n) : Rule n := fun a b c => f c b a

private theorem rv (x : Fin n) : x.rev.val+(x.val+1)=n := by simp [Fin.rev]

private theorem flipReward {a b c : Fin n} (h : reward f l a b c) :
    reward (mirror f) l c.rev b.rev a.rev := by
  obtain ⟨hl,ha,hb,hc,s,h1,h2,h3,h4,h5,h6⟩ := h
  have r₁ := rv a
  have r₂ := rv b
  have r₃ := rv c
  have r₄ := rv l
  refine ⟨by omega,by omega,by omega,by omega,s,h6,h5,h4,?_,?_,?_⟩ <;> simp [mirror,h1,h2,h3]

private theorem flipCorner {a b c d : ℕ} (h : Corners f l k a b c d)
    (ad : a ≤ n) (bd : b ≤ n) (cd : c ≤ n) (dd : d ≤ n) :
    Corners (mirror f) l k (n-d) (n-c) (n-b) (n-a) := by
  obtain ⟨⟨x,y,z,e,hx,hy,hz⟩,⟨u,v,w,e',hu,hv,hw⟩⟩ := h
  have r₁ := rv x
  have r₂ := rv y
  have r₃ := rv z
  have r₄ := rv u
  have r₅ := rv v
  have r₆ := rv w
  exact ⟨⟨_,_,_,flipReward e',by omega,by omega,by omega⟩,
    ⟨_,_,_,flipReward e,by omega,by omega,by omega⟩⟩

private def flipFrame (w : Frame f l k) : Frame (mirror f) l k := by
  obtain ⟨i,j,m,li,ij,jm,mu,b,c,left,right⟩ := w
  have rn := rv l
  refine ⟨n-m,n-j,n-i,by omega,by omega,by omega,by omega,by omega,by omega,?_,?_⟩
  · intro le
    have hc := flipCorner (right (by omega)) (by omega) (by omega) (by omega) (by omega)
    rw [show n-l.rev.val = l.val+1 by omega] at hc
    exact hc
  · intro le
    have hc := flipCorner (left (by omega)) (by omega) (by omega) (by omega) (by omega)
    rw [show n-(l.val+1) = l.rev.val by omega] at hc
    exact hc

set_option maxHeartbeats 400000 in
private theorem oriented (hf : Alt f) (hn : n = 100000*k) (_hk : 0 < k)
    (hl : l.val < k) (ht : t.val = l.val + 9000*k) (a : Frame f l k) (b : Frame f t k)
    (long : l.val+1+14000*k ≤ a.i) : False := by
  obtain ⟨i,j,m,li,ij,jm,mu,lb,lc,L,_⟩ := a
  obtain ⟨i',j',m',li',ij',jm',mu',lb',lc',L',R'⟩ := b
  change l.val+1+14000*k ≤ i at long
  have rn := rv l
  have tn := rv t
  have h₀ : t.val+1+22*k ≤ i := by omega
  have h₁ : i+22*k ≤ j := by omega
  have h₂ : j+22*k ≤ m := by omega
  have h₃ : i+22*k ≤ j' := by omega
  have h₄ : j'+22*k ≤ m := by omega
  have h₅ : i'+22*k ≤ j' := by omega
  have h₆ : j'+22*k ≤ m' := by omega
  have h₇ : j+22*k ≤ t.rev.val := by omega
  have h₈ : i' ≤ i+22*k → j'+22*k ≤ j ∧ m'+11*k ≤ t.rev.val := by intro he; omega
  clear lb lc lb' lc'
  obtain ⟨⟨x,y,z,e,hx,hy,hz⟩,⟨u,v,w,d,hu,hv,hw⟩⟩ := L (by omega)
  obtain ⟨s,_,sM,_⟩ := bits e
  obtain ⟨r,_,rM,_⟩ := bits d
  have eq := compareBits hf sM rM (by omega) (by omega) (by omega)
  have cut : i' ≤ i+22*k := by
    by_contra! h
    obtain ⟨⟨x',y',z',e',hx',hy',hz'⟩,⟨u',v',w',d',hu',hv',hw'⟩⟩ := L' (by omega)
    obtain ⟨s',_,sM',_⟩ := bits e'
    obtain ⟨r',rL',rM',_⟩ := bits d'
    have b₁ := compareBits hf sM' rM (by omega) (by omega) (by omega)
    have b₂ := compareBits hf sM' rM' (by omega) (by omega) (by omega)
    have b₃ := compareBits hf rL' rM (by omega) (by omega) (by omega)
    have bad : r' = !r' := b₃.trans (b₁.symm.trans b₂)
    cases r' <;> contradiction
  obtain ⟨h₉,h₁₀⟩ := h₈ cut
  obtain ⟨u',v',w',d',hu',hv',hw'⟩ := (R' h₁₀).2
  obtain ⟨r',rL',rM',_⟩ := bits d'
  have b₁ := compareBits hf rL' rM (by omega) (by omega) (by omega)
  have b₂ := compareBits hf sM rM' (by omega) (by omega) (by omega)
  have bad : r' = !r' := b₁.trans (eq.symm.trans b₂)
  cases r' <;> contradiction

theorem conflict (hf : Alt f) (hn : n = 100000*k) (hk : 0 < k)
    (hl : l.val < k) (ht : t.val = l.val + 9000*k) (a : Frame f l k) (b : Frame f t k) :
    False := by
  by_cases left : l.val+1+14000*k ≤ a.i
  · exact oriented hf hn hk hl ht a b left
  have hm : Alt (mirror f) := fun _ _ _ _ _ _ ha hb hc => hf hc hb ha
  have rn := rv l
  have h₁ := a.lenB
  have h₂ := a.lenC
  apply oriented hm hn hk hl ht (flipFrame a) (flipFrame b)
  change l.val+1+14000*k ≤ n-a.m
  omega

end Colouring.Strict
