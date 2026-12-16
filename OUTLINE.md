# Outline of the proof of the lower bound

The paper describes the structure of the proof of the lower bound in four steps. This file lists, for each step, the Lean files and declarations that carry it. Names are given without their namespaces. All files are in `Formal/`.

The outline is a reading guide. It was matched to the Lean statements by reading them. It is not itself checked by Lean.

## Step 1. Compression and selection

| Content | File | Declarations |
|---|---|---|
| Rearranging the three coordinates preserves the mean and does not increase p | `Mean.lean` | `compression` |
| The threshold F and its monotonicity | `CompactCut.lean` | `threshold`, `threshold_mono`, `threshold_ae` |
| An optimizer of minimum mean in the monotone normal form | `Selection.lean` | `attainment` |
| The theorem follows from a lower bound for such an optimizer | `Target.lean` | `exact_iff_selected` |

## Step 2. The two prices

| Content | File | Declarations |
|---|---|---|
| The gain G, the coefficient gamma_* and the quartic bound in both directions | `Envelope.lean` | `gainMax`, `gamma`, `monotone_scale`, `prefix_upper`, `quartic`, `supporting`, `gamma_lower` |
| Contact prices, the largest contact price, strictness at price one | `Contact.lean` | `downward`, `strict_one`, `contact_price`, `first_contact` |
| The preliminary bound 13/54 | `Colouring.lean` | `optimum_lower_bound` |
| The tangency identities at the contact price | `SharpTransfer.lean` | `Contact`, `moments` |
| The restricted family at price one and its least agreement B_* | `TreeBinary.lean` | `split_identity`, `support_on_cube_attained`, `envelope_feasible`, `minimum_binary` |
| The stationary point k_* and the bounds on gamma_* | `SharpCap.lean` | `BinaryMinimum`, `binary_minimum` |
| The stationary point k_* and the bounds on gamma_* | `BinaryRoot.lean` | `binary_root` |
| Equality with the restricted family suffices | `FinalReduction.lean` | `exact_iff_binary`, `necessary_counterexample` |
| The contact optimizer has equal cuts | `TreeContactProjection.lean` | `contact_of_cover` |
| The diagonal calculation gives gamma_* = gamma_T | `DiagonalFinal.lean` | `of_absorption` |
| A null plateau forces equal cuts | `StrictCutFinal.lean` |  |
| Equal cuts give the restricted optimum | `DeleteEqual.lean` | `equal_binary` |

## Step 3. Unequal cuts

| Content | File | Declarations |
|---|---|---|
| Flat upper traces on (0,t) | `LowProfile.lean` | `FlatLow` |
| The endpoint representative g | `TreeEndpoints.lean` | `Endpoint` |
| The modified optimizer h | `TreeSpikeReset.lean` | `SpikeReset` |
| The prefix of equal strips and the decisions of h on it | `StripPrefix.lean` | `Uniform`, `Prefix` |
| The three rules with their relations | `StrictResidualFrame.lean` | `Frame` |
| The bound q - t <= 0.08 | `SharpLargeExclusion.lean` | `no_large_gap` |
| The bound q - t < 0.096 (1 - q - t) | `SharpEulerConclusion.lean` | `narrow` |
| A counterexample yields the three rules | `TreeExactReduction.lean` | `residual_counterexample` |

## Step 4. Excluding the residual

| Content | File | Declarations |
|---|---|---|
| The map iota | `StrictWeightedMap.lean` | `ι` |
| The residual rule | `StrictWeightedRule.lean` | `residual` |
| The area A | `TreeWeightedLayer.lean` | `rise`, `total` |
| A > 0, the bound on D/K, the common length v with both tests | `TreeMatchJoin.lean` | `small_gap`, `actual_area`, `necessary` |
| The quantities K, D, H and the integrated test | `SharpMatchPrice.lean` | `coreK`, `coreD`, `coreF`, `AtPrice`, `narrow` |
| The second prefix and its stopping bound | `TreeMatchInduct.lean` | `distance`, `advance` |
| The choice of the pair | `TreeMatchHit.lean` | `hit` |
| The pair test at the chosen pair | `TreeMatchPair.lean` | `active_test` |
| The pair test | `SharpMatchActive.lean` | `active` |
| The upper bound for the complementary cost | `SharpMatchNetUpper.lean` | `narrow_net` |
| The lower bound for the same cost | `SharpMatchNet.lean` | `net_lower` |
| The contradiction | `SharpMatchDecision.lean` | `decision` |
| The contradiction applied | `SharpMatchClosure.lean` | `closure` |
| No counterexample exists. The optimum | `TreeExact.lean` | `frame_excluded`, `optimum` |

## Notation

| Paper | Lean |
|---|---|
| the gain G, the coefficients gamma_* and gamma_T | `gainMax`, `gamma`, `gammaT` |
| the quartic B_* | `Sharp.binary gamma` |
| the value P_tree | `treeValue`, equal to `P Tree.u` |
| the threshold F and the upper trace | `threshold`, `upperTrace` |
| the cuts q and t of a rule f | `lowerCut f` and `lowerCut (flipOuter f)` |
| the residual rule | `residual g l` |
| the area A | `WeightedLayer.total` |
| the quantities K, D, H | `coreK`, `coreD`, `coreF` |
| the parameter rho | the variable `r` in `TreeMatchJoin.lean`, not the root `Tree.r` |

## The upper bound

The formal witness is `Colouring.Tree.algorithm` (`Tree.lean`, `TreeTail.lean`, `TreeStrip.lean`, `TreeJump.lean`, `TreeMass.lean`, `TreeAttainment.lean`). Its value is computed in `Tree.lean` and its optimality is `Colouring.Tree.tree_optimal`. It is written with other conventions than the rule of the paper. See the README.
