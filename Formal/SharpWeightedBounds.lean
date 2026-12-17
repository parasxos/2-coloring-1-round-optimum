module

public import SharpWeightedInputs

@[expose] public section


/-! W08. All scalar bounds in original coordinates, conditional only
on the two concrete rank variations. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large
variable {f g h : Rule} {e X s m l : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)


abbrev Parameters (f g:Rule) (l:I) := Localize.Given (1/u g) (z g) (y g l)
  (eCost f g) Sharp.κ₀ (mid g l) (leftWidth g l) (rightWidth g l) (costA g l) (costB g l)

structure Bounds (g:Rule) (l:I) : Prop where
  length : 3.90*u g<1
  gap : Large.gap g<0.068*u g
  height_min : 0.084*u g<height g l
  central : 0.104*u g+0.15*Large.gap g<height g l+Large.gap g/2
  alpha_min : 0.28*u g<α g l
  beta_min : 0.35*u g<β g l
  beta_max : β g l<0.56*u g
  lower : -0.045*u g<β g l-α g l
  upper : β g l-α g l<0.23*u g
  first : A₀ g l<0.011*(u g)^2
  second : B₀ g l<0.011*(u g)^2
  joint : A₀ g l+B₀ g l<0.013*(u g)^2

include a b c
theorem parameters_of (ha:BottomAction f g h l) (hx:GuestTrial f g h l) : Parameters f g l := by
  have hw := Mark.wide a b c
  have hu := upos a.term.sel
  obtain ⟨hl,hr,hb⟩ := normalized_budget a b c
  refine ⟨rfl,⟨n,cubic_inputs a b c⟩,(div_lt_iff₀ hu).mpr hw.small,(lt_div_iff₀ hu).mpr hw.height,
    Mark.small_height a b c,?_,?_,div_nonneg (A_nn a b c) (sq_nonneg _),
    div_nonneg (B_nn a b c) (sq_nonneg _),(caps a b c).1,(caps a b c).2,hl,hr,hb,
    normalized_exchange a b c hx,normalized_euler a b c,revenue a b c ha⟩
  · rw [first_normal]
    exact ⟨(lt_div_iff₀ hu).mpr hw.αmin,(div_lt_iff₀ hu).mpr hw.αmax⟩
  rw [second_normal]
  exact ⟨(lt_div_iff₀ hu).mpr hw.βmin,(div_lt_iff₀ hu).mpr hw.βmax⟩

omit a b c in
theorem Parameters.bounds_of (hu:0<u g) (d:Parameters f g l) : Bounds g l := by
  have hl := d.left_bound
  have hr := d.right_bound
  have hm := d.beta_lower
  rw [first_normal] at hl
  rw [second_normal] at hr hm
  have hh : rightWidth g l+z g-leftWidth g l=(β g l-α g l)/u g := by
    unfold leftWidth rightWidth z i₀ j₀
    field_simp
    ring
  have hs := d.difference_lower
  have ht := d.difference_upper
  rw [hh] at hs ht
  have hj := d.width_sum
  unfold costA costB at hj
  rw [←add_div] at hj
  have hp := pow_pos hu 2
  refine ⟨(lt_div_iff₀ hu).mp d.Nlo,(div_lt_iff₀ hu).mp d.narrow,(lt_div_iff₀ hu).mp d.high,
    ?_,(lt_div_iff₀ hu).mp hl,(lt_div_iff₀ hu).mp hm,(div_lt_iff₀ hu).mp hr,
    (lt_div_iff₀ hu).mp hs,(div_lt_iff₀ hu).mp ht,(div_lt_iff₀ hp).mp d.first_width,
    (div_lt_iff₀ hp).mp d.second_width,(div_lt_iff₀ hp).mp hj⟩
  have h₀ : 0.104+0.15*z g < mid g l := by
    linarith only [d.estimate,pow_le_pow_left₀ (by norm_num) d.high.le 3,
      mul_nonneg d.cp.le (add_nonneg d.ga
        (sq_nonneg (1/2-mid g l/2+z g/4-rightWidth g l)))]
  unfold mid y z at h₀
  field_simp at h₀
  linarith only [h₀]

theorem bounds_of (ha:BottomAction f g h l) (hx:GuestTrial f g h l) : Bounds g l :=
  Parameters.bounds_of (upos a.term.sel) (parameters_of a b c ha hx)

#print axioms parameters_of
#print axioms bounds_of
end Colouring.Continuum.Residual.Arms.Swap
