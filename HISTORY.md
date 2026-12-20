# History

Corrections and additions are listed here, newest first. Earlier states remain
in the Git history.

## 20 December 2026

- The README now says that the written proof of the lower bound is in
  preparation for version 2 of the paper, which is not yet public.

## 18 December 2026

- Named the two AI models and described what they and the author did
  (`README.md`, section How it was produced, and `Formal/formalization.yaml`).
- The source note for arXiv:2612.26328 now says only that this formalization
  contains a complete proof of the lower bound.
- No change to the proof.

## 17 December 2026

- Ported the sources to Lean 4.37.0, Mathlib v4.37.0 and Lean's module
  system. The proofs of 165 lemmas and theorems were repaired for the newer
  Mathlib. No theorem statement changed.
- Fifteen helper declarations that were private are now public, as the module
  system requires for names used in public statements. The signature of
  `Colouring.Tree.avg` now writes out the type `Fin 3 → I`.
- The standalone statement now imports only Mathlib and repeats the
  definitions of the model.
- `recheck.py` now builds with Lake. Removed `verify.py`, `KernelReplay.lean`,
  `ComparatorChallenges/check.py` and the Dockerfile, which the port made
  obsolete. Comparator is now run as `lake comparator`.
- Comparator, with every checker that ships with Lean, accepts the ported
  proof. That run had no sandbox.
- Added the arXiv identifier of the paper, arXiv:2612.26328 (`README.md`,
  `Formal/formalization.yaml`).

## 16 December 2026

- Added a standalone statement of the result and proofs of it from the main
  theorems (`Formal/ComparatorChallenges`, `Formal/Solution`).
- Added an outline of the proof by Lean file (`OUTLINE.md`) and a catalogue
  entry (`Formal/formalization.yaml`).
- Rewrote the README. Added a citation entry and this file.
- Listed every module of the proof as a Lake target (`Formal/lakefile.toml`) and ran Comparator on the standalone statement. It accepts the proof.
- No change to the proof.

## 13 December 2026

- First release: the Lean 4 proof of the exact optimum.
