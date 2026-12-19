# Optional arithmetic checks

These programs accompany the written proof in *The exact optimum for 2-coloring cycles in one round* (arXiv:2612.26328). They cover selected identities, rational bounds and finite counting examples. They do not generate any input to the paper or verify the entire proof. The Lean proof follows a different argument.

From the repository root, use a standard Python 3.11 or newer installation with assertions enabled. No third-party packages, network access, Lean installation or additional data are needed.

~~~sh
unset PYTHONOPTIMIZE
python3 -B checks/run.py
~~~

The runner executes ten checks and stops on failure. A successful run ends with `All checks passed.` You can also run any check by itself, for example `python3 -B checks/identities.py`.

| Files | Scope |
| --- | --- |
| `constants.py`, `identities.py` | Root brackets, values, quartics, signed squares and deliberate sign errors in both orders |
| `first.py`, `scalar.py`, `long_band.py` | Deletion, imposing decisions, bounds on product loss, long bands and displacement of total length |
| `counts.py`, `transport.py` | Finite counting examples, strip identities, Euler derivative, boundary constants and return trial |
| `geometry.py`, `area.py`, `high.py` | Height and area bounds, tangents, reduced polynomials, narrow and wide ranges of the last comparison |

The programs do not parse the manuscript. Agreement with the text and the analytic hypotheses of the comparisons require separate review.
