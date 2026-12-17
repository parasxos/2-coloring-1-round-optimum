module

public import SharpSpikeCheck

@[expose] public section


/-! A05. All 222 leaves are reevaluated by the Lean kernel. -/

namespace Colouring.Sharp.SpikeCheck

set_option maxHeartbeats 0 in
theorem certified : check startT startG 18 = true := by decide +kernel

#print axioms certified
end Colouring.Sharp.SpikeCheck
