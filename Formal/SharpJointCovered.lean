module

public import SharpJointCert000
public import SharpJointCert001
public import SharpJointCert002
public import SharpJointCert003
public import SharpJointCert004
public import SharpJointCert005
public import SharpJointCert006
public import SharpJointCert007
public import SharpJointCert008
public import SharpJointCert009
public import SharpJointCert010
public import SharpJointCert011
public import SharpJointCert012
public import SharpJointCert013
public import SharpJointCert014
public import SharpJointCert015
public import SharpJointCert016
public import SharpJointCert017
public import SharpJointCert018
public import SharpJointCert019
public import SharpJointCert020
public import SharpJointCert021
public import SharpJointCert022
public import SharpJointCert023
public import SharpJointCert024

@[expose] public section


/-! W16. Closed cover of all compatible parent parameters. -/
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Dyadic
set_option maxHeartbeats 1000000
theorem certified : Covered (Box.span (29/100) (625/1000)) (Box.span (-45/1000) (23/100)) (Box.span 0 (68/1000)) :=
  (joinX (joinX (joinY cert000 (joinX cert001 (joinY cert002 cert003))) (joinY cert004 (joinX (joinY cert005 (joinX (joinY cert006 cert007) (joinY cert008 (joinY cert009 (joinX cert010 cert011))))) (joinY cert012 (joinX (joinY cert013 (joinX (joinY cert014 cert015) cert016)) (joinY cert017 (joinY cert018 cert019))))))) (joinX (joinY cert020 (joinX (joinY cert021 cert022) cert023)) cert024))
#print axioms certified
end Colouring.Continuum.Residual.Localize.Joint
