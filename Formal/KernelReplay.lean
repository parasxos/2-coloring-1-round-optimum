import LeanChecker

/- Run the replay function shipped in LeanChecker once per local module. The
   imported libraries are held fixed and the declarations of the selected
   module are replayed by the Lean kernel. Sequential invocation bounds the
   number of simultaneous Mathlib environments. This driver is outside the
   library's import graph. -/
unsafe def replayColouring : IO Unit := do
  for mod in [`Colouring.Common, `Colouring.Quad, `Colouring.Compression,
              `Colouring.Orbit, `Colouring.Baseline, `Colouring.Bounds,
              `Colouring.Cancel, `Colouring.Counts, `Colouring.Fold,
              `Colouring.Loss, `Colouring.Reward, `Colouring.RewardCount,
              `Colouring.Six, `Colouring.Finite, `Colouring.Sampling,
              `Colouring.Unrestricted, `Colouring] do
    IO.println s!"Kernel replay: {mod}"
    replayFromImports mod
  IO.println "Kernel replay passed for all 17 project modules."

#eval replayColouring
