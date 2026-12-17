module

public import SharpSupportScale

@[expose] public section


/-! W04. Sharpened localization and the two extension margins in
the original units of the parent. -/
namespace Colouring.Continuum.Residual.Support

structure Extension (u z h α β:ℝ) : Prop where
  small : z<0.077*u
  height : 0.078*u<h
  αmin : 0.18*u<α
  αmax : α<0.48*u
  βmin : 0.34*u<β
  βmax : β<0.6*u
  first : Euler.rawW u z h α β 0.16/(β-h-z)*(z+(α-h)*(h+z)/h)<h*(α-h)*(α-h-z)
  second : α+Euler.rawW u z h α β 0.16/(β-h-z)/(α-h-z)<u+2*h-(h+z)
  Acap : Euler.rawW u z h α β 0.16/(α-h)<0.05*u^2
  Bcap : Euler.rawW u z h α β 0.16/(β-h-z)<0.04*u^2

end Colouring.Continuum.Residual.Support
