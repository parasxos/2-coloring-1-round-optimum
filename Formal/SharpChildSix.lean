module

public import SharpChildConcave

@[expose] public section


/-! W18. The six endpoint evaluations, including the last interval
where the sum of the two cuts is constant. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Flat
variable {H t q : ℝ}

lemma at_height (h₁:0.103≤H) (h₂:H≤0.127) (hq:0≤q)
    (hs:q+t≤1) (ha:0<bound 0.103 t q) (hb:0<bound 0.127 t q) : 0<bound H t q := by
  let s := (0.127-H)*(125/3)
  have he := chord (s:=s) (by unfold s;linarith only [h₂]) (by unfold s;linarith only [h₁])
    hq hq (by unfold slack;linarith only [hs]) (by unfold slack;linarith only [hs])
    (by rw [sub_self,mul_zero]) ha hb
  rwa [show blend s 0.103 0.127 = H by unfold blend s;ring,
    show blend s t t=t by unfold blend;ring,show blend s q q=q by unfold blend;ring] at he

lemma endpoint (h₁:0.103≤H) (h₂:H≤0.127) (ht:0.28≤t) (ht':t≤0.56) :
    0<bound H t (min (t+0.23) (min 0.56 (1-t))) := by
  have ha : 0<bound H 0.28 0.51 :=
    at_height h₁ h₂ (by norm_num) (by norm_num) (by norm_num [bound,slack]) (by norm_num [bound,slack])
  have hb : 0<bound H 0.33 0.56 :=
    at_height h₁ h₂ (by norm_num) (by norm_num) (by norm_num [bound,slack]) (by norm_num [bound,slack])
  have hc : 0<bound H 0.44 0.56 :=
    at_height h₁ h₂ (by norm_num) (by norm_num) (by norm_num [bound,slack]) (by norm_num [bound,slack])
  rcases le_or_gt t 0.33 with h|h
  · rw [min_eq_left (le_min (by linarith only [h]) (by linarith only [h]))]
    let s := (0.33-t)*20
    have hh := chord (s:=s) (by unfold s;linarith only [h]) (by unfold s;linarith only [ht])
      (by norm_num) (by norm_num) (by unfold slack;linarith only [h₁]) (by unfold slack;linarith only [h₁])
      (by unfold slack;linarith) ha hb
    rwa [show blend s H H=H by unfold blend;ring,show blend s 0.28 0.33=t by unfold blend s;ring,
      show blend s 0.51 0.56=t+0.23 by unfold blend s;ring] at hh
  rw [min_eq_right ((min_le_left _ _).trans (by linarith only [h]))]
  rcases le_or_gt t 0.44 with h'|h'
  · rw [min_eq_left (by linarith only [h'])]
    let s := (0.44-t)*(100/11)
    have hh := chord (s:=s) (by unfold s;linarith only [h']) (by unfold s;linarith only [h])
      (by norm_num) (by norm_num) (by unfold slack;linarith only [h₁]) (by unfold slack;linarith only [h₁])
      (by rw [sub_self,mul_zero]) hb hc
    rwa [show blend s H H=H by unfold blend;ring,show blend s 0.33 0.44=t by unfold blend s;ring,
      show blend s 0.56 0.56=0.56 by unfold blend;ring] at hh
  rw [min_eq_right (by linarith only [h'])]
  have he : 0<bound H 0.56 0.44 :=
    at_height h₁ h₂ (by norm_num) (by norm_num) (by norm_num [bound,slack]) (by norm_num [bound,slack])
  let s := (0.56-t)*(25/3)
  have hh := chord (s:=s) (by unfold s;linarith only [ht']) (by unfold s;linarith only [h'])
    (by norm_num) (by norm_num) (by unfold slack;linarith only [h₁]) (by unfold slack;linarith only [h₁])
    (by unfold slack;linarith) hc he
  rwa [show blend s H H=H by unfold blend;ring,show blend s 0.44 0.56=t by unfold blend s;ring,
    show blend s 0.56 0.44=1-t by unfold blend s;ring] at hh

theorem estimate (h₁:0.103≤H) (h₂:H≤0.127) (ht:0.28≤t) (ht':t≤0.56)
    (hq:0≤q) (hq':q≤0.56) (hd:q-t≤0.23) (hs:q+t≤1) : 0<bound H t q := by
  let p := min (t+0.23) (min 0.56 (1-t))
  have hp : q≤p := le_min (by linarith only [hd]) (le_min hq' (by linarith only [hs]))
  have hk : 1/16<slack H t p := by
    have he : p≤1-t := (min_le_right _ _).trans (min_le_right _ _)
    unfold slack
    linarith only [he,h₁]
  have hw : slack H t p≤ slack H t q := by unfold slack;linarith only [hp]
  have hr := div_le_div₀ (hq.trans hp) hp (by linarith only [hk]) hw
  have hu := div_le_div₀ (sq_nonneg p) (pow_le_pow_left₀ hq hp 2) (sub_pos.mpr hk)
    (sub_le_sub_right hw _)
  have hh : 0<bound H t p := endpoint h₁ h₂ ht ht'
  unfold bound at hh ⊢
  linarith only [hh,hr,hu]

#print axioms estimate
end Colouring.Continuum.Residual.Localize.Flat
