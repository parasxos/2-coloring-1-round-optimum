module

public import SharpCertified
public import TreeCoverSound

@[expose] public section


/-! No real tuple can satisfy all the inequalities of a failed
contact. The geometric transfer from actual optimizers is independent
of the choice of subdivision. -/

namespace Colouring

theorem contactCover : ContactCover := contactCover_of_covered Sharp.Cover.certified

#print axioms contactCover

end Colouring
