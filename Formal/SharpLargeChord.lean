module

public import StrictMatchingShell

@[expose] public section


/-! A12. Chords for the two local charges of joint-large-flat (4).
The charge estimates and interpolation are homogeneous in the unit u. -/
noncomputable section
namespace Colouring.Continuum.Large

def firstPrice (d h v α : ℝ) := (v+d)*max (α-h) 0

def lastPrice (u d h p β : ℝ) :=
  max (p*(β-h-d)+d*max (p-(u-d)) 0) 0

theorem interpolate {x y M B : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (_hM : 0 ≤ M)
    (hz : y = 0 → B ≤ 0) (h : y*B ≤ x*M) : B ≤ M/y*x := by
  rcases (hx.trans hxy).eq_or_lt with he|he
  · rw [← he,div_zero,zero_mul]
    exact hz he.symm
  rw [div_mul_eq_mul_div,le_div_iff₀ he]
  linarith only [h]

theorem first_chord {d h v α x : ℝ} (hd : 0 ≤ d) (hh : 0 ≤ h) (hv : 0 ≤ v)
    (hx : 0 ≤ x) (ha : x ≤ α) :
    (v+d)*max (x-h) 0 ≤ firstPrice d h v α / α * x := by
  unfold firstPrice
  apply interpolate hx ha (mul_nonneg (add_nonneg hv hd) (le_max_right _ _))
  · intro he
    rw [max_eq_right (by linarith : x-h ≤ 0),mul_zero]
  rcases le_total (x-h) 0 with he|he
  · rw [max_eq_right he,mul_zero,mul_zero]
    exact mul_nonneg hx (mul_nonneg (add_nonneg hv hd) (le_max_right _ _))
  rw [max_eq_left he,max_eq_left (show 0 ≤ α-h by linarith)]
  linarith only [mul_nonneg (mul_nonneg (add_nonneg hv hd) hh) (sub_nonneg.mpr ha)]

theorem last_chord {u d h p β y T E : ℝ} (hd : 0 ≤ d) (hu : d ≤ u) (hh : 0 ≤ h)
    (hy : 0 ≤ y) (hb : y ≤ β) (ht : 0 ≤ T) (hp : T ≤ p) :
    (y-h-d)*T + d*max (T-(u-d)) 0 + min E (d*T) ≤
      lastPrice u d h p β / β * y + E := by
  refine add_le_add ?_ (min_le_left _ _)
  have he : max (T-(u-d)) 0 ≤ T := max_le (by linarith) ht
  have he' : d*max (T-(u-d)) 0 ≤ d*T := mul_le_mul_of_nonneg_left he hd
  have ht' : 0 ≤ p := ht.trans hp
  have hb' : 0 ≤ β := hy.trans hb
  unfold lastPrice
  apply interpolate hy hb (le_max_right _ _)
  · intro hz
    linarith only [he',mul_nonpos_of_nonpos_of_nonneg
      (show y-h ≤ 0 by linarith) ht]
  have hi : p*max (T-(u-d)) 0 ≤ T*max (p-(u-d)) 0 := by
    rcases le_total (T-(u-d)) 0 with hk|hk
    · rw [max_eq_right hk,mul_zero]
      exact mul_nonneg ht (le_max_right _ _)
    rw [max_eq_left hk,max_eq_left (by linarith : 0 ≤ p-(u-d))]
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hp)]
  have hs : (β-h-d)*T + d*max (T-(u-d)) 0 ≤
      max (p*(β-h-d)+d*max (p-(u-d)) 0) 0 := by
    rcases ht'.eq_or_lt with e|e
    · have hT : T=0 := by linarith
      rw [hT,max_eq_right (by linarith : 0-(u-d) ≤ 0),mul_zero,mul_zero,add_zero]
      exact le_max_right _ _
    apply le_of_mul_le_mul_left _ e
    calc
      _ ≤ T*(p*(β-h-d)+d*max (p-(u-d)) 0) := by
          linarith only [mul_le_mul_of_nonneg_left hi hd]
      _ ≤ T*max (p*(β-h-d)+d*max (p-(u-d)) 0) 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) ht
      _ ≤ _ := mul_le_mul_of_nonneg_right hp (le_max_right _ _)
  linarith only [mul_le_mul_of_nonneg_left hs hy,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb)
      (show -(h+d)*T+d*max (T-(u-d)) 0 ≤ 0 by linarith only [he',mul_nonneg hh ht])]

theorem last_cap {u d h p β y T E : ℝ} (hh : 0 ≤ h) (he : E ≤ d*(u-d))
    (hy : 0 ≤ y) (hb : y ≤ β) (ht : 0 ≤ T) (hp : T ≤ p) :
    (y-h-d)*T + d*max (T-(u-d)) 0 + min E (d*T) ≤
      p*max (β-h) 0 / β * y := by
  have hs : (y-h-d)*T + d*max (T-(u-d)) 0 + min E (d*T) ≤ (y-h)*T := by
    rcases le_total T (u-d) with h'|h'
    · rw [max_eq_right (by linarith : T-(u-d) ≤ 0)]
      linarith only [min_le_right E (d*T)]
    rw [max_eq_left (by linarith : 0 ≤ T-(u-d))]
    linarith only [min_le_left E (d*T),he]
  refine hs.trans ((mul_le_mul (le_max_left _ _) hp ht (le_max_right _ _)).trans ?_)
  rw [mul_comm]
  simpa only [add_zero,firstPrice] using first_chord (d:=0) le_rfl hh (ht.trans hp) hy hb

/-- Conversion from integrated slopes to a corner bound, including zero sides. -/
theorem corner {s m u α β X Y : ℝ}
    (hm : 0 ≤ m) (hm' : m ≤ α*β) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hs : s ≤ -u*m + X/α*m + Y/β*m) (hp : 0 < s) :
    s ≤ -u*α*β+X*β+Y*α := by
  have mp : 0 < m := hm.lt_of_ne (by rintro he; rw [← he] at hs; linarith)
  have ap : 0 < α := ha.lt_of_ne (by rintro he; rw [← he] at hm'; linarith)
  have bp : 0 < β := hb.lt_of_ne (by rintro he; rw [← he] at hm'; linarith)
  have he : s ≤ (-u+X/α+Y/β)*m := by linarith only [hs]
  have hpos := pos_of_mul_pos_left (hp.trans_le he) hm
  refine (he.trans (mul_le_mul_of_nonneg_left hm' hpos.le)).trans_eq ?_
  field_simp

#print axioms first_chord
#print axioms last_chord
#print axioms last_cap
#print axioms corner
end Colouring.Continuum.Large
