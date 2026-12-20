# The exact optimum for 2-coloring cycles in one round

This repository contains a Lean 4 proof of the result below and
[optional arithmetic checks](#optional-arithmetic-checks) for a written
proof of the lower bound that is in preparation. The result was obtained by Paris Moschovakos (CERN) with two AI
models, GPT-6.3 Astra and Claude Fable 5.2. See
[How it was produced](#how-it-was-produced).

## Result

In one round on a directed cycle of length at least four, every node draws an
independent uniform random label and applies a common measurable rule to its
own label and those of its two neighbors to choose one of two colors. Let p*
be the least expected fraction of monochromatic edges. Flin, Raevskaya,
Stimpert, Suomela and Yang ([arXiv:2603.04235](https://arxiv.org/abs/2603.04235))
proved 0.23879 ≤ p* < 0.24118. The exact value is

    p* = 1/4 − u(1−u)²/16 = 0.2411583850844628...

where r is the positive root of r³ + 3r = 1 and u is the unique root of
(4 − 6r²)u³ − 9u² + 6u − 1 = 0 in (0.2546266, 0.2546267). An explicit rule
attains it.

The paper is [arXiv:2612.26328](https://arxiv.org/abs/2612.26328).

## The written proof

Version 1 of the paper gives the exact value and the algorithm that
attains it, and outlines the proof of the lower bound. Version 2, in
preparation and not yet public, adds a self-contained written proof of
the lower bound. It allows
a rule to omit an interval of labels in exchange for an explicit payment.
At fixed total length and gap between the cuts, the proof chooses a
maximizer with the shortest retained interval. After reflection and
rescaling, the unchanged part of the rule competes in the same enlarged
problem. This comparison recovers the parameters of the recursion.

In version 2, Section 6 explains the comparison. Appendices A to I give the details
needed to check the proof by hand. Appendix J relates it to the
[original Lean proof at `23d8240`](https://github.com/parasxos/2-coloring-1-round-optimum/tree/23d8240bf37b688e84f40ece906558445b2c0484/Formal).
Lean establishes the same theorem by a different argument.

## Optional arithmetic checks

From the repository root, use Python 3.11 or newer with assertions enabled.
Only the standard library is needed.

```sh
unset PYTHONOPTIMIZE
python3 -B checks/run.py
```

The runner stops on failure. A successful run ends with `All checks passed.`
The [ten checks](checks/README.md) cover selected identities, rational
bounds and finite counting examples. They supply no input to the paper.
The analytic arguments and their hypotheses still require a separate reading.

## Status

This repository is best read as research data: a statement and a
machine-checked proof of it, produced with AI models. No outside
mathematician has reviewed it. The kernel checks below establish that Lean accepts
the proof. They do not replace a reading of the statement, and they say
nothing about parts that are not formalized. Corrections will be recorded in
[HISTORY.md](HISTORY.md).

On credit, precedence and concurrent work we defer to the community.

| Item | State |
|---|---|
| Formal proof | Complete, with no `sorry` in the proof |
| Axioms | `propext`, `Classical.choice`, `Quot.sound` |
| Kernel replay | Passed in the Lean kernel and in four other checkers (lean4lean, nanoda, con-leche, con-ron), with `lake comparator --paranoid`, run without its sandbox |
| Statement | Uses the definitions of Flin et al. unchanged. A standalone statement that imports only Mathlib is in `Formal/ComparatorChallenges`, and Comparator accepts the proof of it |
| Toolchain | Lean 4.37.0 and Mathlib v4.37.0, with Lean's module system |
| Human-readable proof | Version 1 proves the upper bound and outlines the lower bound. A written proof of the lower bound is in preparation for version 2. [OUTLINE.md](OUTLINE.md) maps the Lean proof of the lower bound. |
| Outside review | None |

## The theorems

In `Formal/TreeExact.lean` and `Formal/TreeAttainment.lean`:

```lean
theorem Colouring.unrestricted_optimum {x k : ℝ} (p : Parameters x k) :
    ClassicalAlgorithm.pStar = ENNReal.ofReal (P k) ∧ IsLeast uniformScores (P k)

theorem Colouring.pStar_exact :
    ClassicalAlgorithm.pStar = ENNReal.ofReal (P Tree.u)

theorem Colouring.Tree.tree_optimal :
    algorithm.p = ClassicalAlgorithm.pStar ∧
    algorithm.p = ENNReal.ofReal (1/4-u*(1-u)^2/16) ∧
    ∀ a : ClassicalAlgorithm, algorithm.p ≤ a.p
```

with, in `Formal/Target.lean`,

```lean
def Parameters (x k : ℝ) : Prop :=
  0 < x ∧ x^3+3*x = 1 ∧ 0.2546266 < k ∧ k < 0.2546267 ∧
  (4-6*x^2)*k^3-9*k^2+6*k-1 = 0

def P (k : ℝ) := 1/4 - k*(1-k)^2/16
```

`Parameters` has exactly one solution, by `parameters` and
`parameters_unique`.

How to read these statements:

- `ClassicalAlgorithm`, `p` and `pStar` are the definitions of
  [suomela/2-coloring-1-round](https://github.com/suomela/2-coloring-1-round),
  excerpted with the definitions unchanged into `Formal/Flin.lean` and
  repeated in the standalone statement. A
  `ClassicalAlgorithm` is a Borel measurable map from three labels in [0,1]
  to two colors. `p` is the probability that the rule agrees on two
  overlapping windows of four independent uniform labels. `pStar` is the
  infimum of `p` over all such maps.
- The value of p* is `pStar_exact`, and equally the first part of
  `unrestricted_optimum`.
- Attainment, and minimality over every `ClassicalAlgorithm`, are
  `tree_optimal`.
- `IsLeast uniformScores (P k)` is the same minimum for rules that are
  measurable for the completed product measure. `Formal/Bridge.lean` defines
  `uniformScores` and relates it to `pStar`.
- `Tree.u` is defined in `Formal/TreeConstants.lean`.

The formal witness `Colouring.Tree.algorithm` is the nested construction of
the paper written with other conventions. The low block is the top interval,
the retained cube lies at the bottom of the high cube at every depth, the
local rule outputs one at a strict maximum of the center, and the colors are
reversed at each child. The correspondence between the two descriptions is
not formalized. Lean proves the value for the witness. The paper proves it
for the rule as written there.

## Checking the Lean proof

You need Git, [elan](https://github.com/leanprover/elan) and Python 3.

```sh
cd Formal
lake exe cache get
python3 recheck.py
```

The first command fetches the pinned Mathlib build. The script copies the
sources to a fresh folder and builds every module with Lake, 1,497 in all. It
rejects `sorry`, `admit`, `native_decide`, `axiom`, `unsafe` and
`implemented_by` in every source. The one exception is `sorry` in the
standalone statement, which states the result without proofs. It reads the
axioms of 782 declarations, printed by `Audit.lean`. A successful run ends
with `Clean build passed 1497 modules, 782 audits`.

Of the 782 axiom reports, 780 list `propext`, `Classical.choice` and
`Quot.sound`, one lists `propext` alone and one lists no axiom. The theorems
above are among the 780.

The script does not replay the proofs in the kernel. Comparator does, see the
next section.

A clean build took about twenty minutes on a laptop with 12 cores, after the
Mathlib build was fetched. Lean and Mathlib are pinned in
`Formal/lean-toolchain` and `Formal/lake-manifest.json`.

## Standalone statement

`Formal/ComparatorChallenges/ExactOptimum.lean` states the result in three
theorems without proofs. It imports only Mathlib and repeats the definitions
of the model, so it can be read without the rest of the project.
`Formal/Solution/ExactOptimum.lean` proves the same three statements from the
theorems above. Comparator, which ships with Lean as `lake comparator`,
accepts the pair: the statements agree, the proofs use only the three axioms
above, and the Lean kernel and four other checkers accept the proofs. That
run had no sandbox, because the sandbox needs Linux. See
[Formal/ComparatorChallenges/README.md](Formal/ComparatorChallenges/README.md)
for how to repeat that check.

## Outline of the proof

[OUTLINE.md](OUTLINE.md) lists, for each step of the proof of the lower
bound, the Lean files and declarations that carry it.
`Formal/formalization.yaml` is a catalogue entry for the project.

## Citation

```bibtex
@misc{Moschovakos2026ExactOptimum,
  author = {Paris Moschovakos},
  title = {The exact optimum for 2-coloring cycles in one round},
  year = {2026},
  eprint = {2612.26328},
  archivePrefix = {arXiv},
  primaryClass = {cs.DC},
  note = {Machine-checked proof at \url{https://github.com/parasxos/2-coloring-1-round-optimum}}
}
```

## How it was produced

GPT-6.3 Astra (OpenAI), run in Codex, found the exact value and wrote
the original mathematical argument and Lean proof.

Claude Fable 5.2 (Anthropic), run in Claude Code, reviewed the original argument
independently of the model that wrote it, rebuilt the Lean proof from a clean
state, replayed it in the kernel and checked that the Lean statement is the
problem as posed.

For the port to Lean 4.37, GPT-6.3 Astra repaired the proofs of 165 lemmas
and theorems, and Claude Fable 5.2 checked that no statement changed and
rebuilt the project.

GPT-6.3 Astra produced the new written argument and the optional programs
for version 2, which is in preparation. Multiple sessions of the same model checked the new argument.

Paris Moschovakos initiated and directed the project and decided what
to release. No outside mathematician has reviewed the proof.

## Credit

The bounds that this result closes and the Lean definitions of the model are
due to Flin, Raevskaya, Stimpert, Suomela and Yang. Thanks to the authors of
Lean 4, Mathlib and the other imported libraries.

## License

Apache 2.0, see `LICENSE`. `Formal/Flin.lean` and
`Formal/ComparatorChallenges/ExactOptimum.lean` contain excerpts from
suomela/2-coloring-1-round under the MIT license, see
`Formal/LICENSE-Suomela`.
