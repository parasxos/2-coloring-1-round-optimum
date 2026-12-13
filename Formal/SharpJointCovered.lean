import SharpJointCert000
import SharpJointCert001
import SharpJointCert002
import SharpJointCert003
import SharpJointCert004
import SharpJointCert005
import SharpJointCert006
import SharpJointCert007
import SharpJointCert008
import SharpJointCert009
import SharpJointCert010
import SharpJointCert011
import SharpJointCert012
import SharpJointCert013
import SharpJointCert014
import SharpJointCert015
import SharpJointCert016
import SharpJointCert017
import SharpJointCert018
import SharpJointCert019
import SharpJointCert020
import SharpJointCert021
import SharpJointCert022
import SharpJointCert023
import SharpJointCert024

/-! W16. Closed cover of all compatible parent parameters. -/
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Dyadic
set_option maxHeartbeats 1000000
theorem certified : Covered (Box.span (29/100) (625/1000)) (Box.span (-45/1000) (23/100)) (Box.span 0 (68/1000)) :=
  (joinX (joinX (joinY cert000 (joinX cert001 (joinY cert002 cert003))) (joinY cert004 (joinX (joinY cert005 (joinX (joinY cert006 cert007) (joinY cert008 (joinY cert009 (joinX cert010 cert011))))) (joinY cert012 (joinX (joinY cert013 (joinX (joinY cert014 cert015) cert016)) (joinY cert017 (joinY cert018 cert019))))))) (joinX (joinY cert020 (joinX (joinY cert021 cert022) cert023)) cert024))
#print axioms certified
end Colouring.Continuum.Residual.Localize.Joint
