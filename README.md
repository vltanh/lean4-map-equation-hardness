# Hardness of the two-level map equation

**There is no multiplicative PTAS on general unweighted graphs unless P = NP.** For every fixed factor strictly below **1.01**, it is NP-hard to find a partition that close to optimal. This holds even on connected, simple, unweighted bipartite expanders of logarithmic girth, for every sufficiently large fixed degree. The degree threshold depends on the requested factor.

- [Multiplicative gap paper](paper/relative_gap.pdf) · [LaTeX](paper/relative_gap.tex) · [Graph-level Lean theorems](MapEquation/Regular.lean)
- [Cubic graph paper](paper/map_equation.pdf) · [LaTeX](paper/map_equation.tex) · [Cubic Lean theorems](MapEquation/Hardness.lean)
- [Axiom audit](Audit.lean) · [Independent checks](checks/relative.py)

The guarantee concerns the ordinary two-level map equation over **all partitions**, with the full stationary entropy included. It gives a worst-case limitation for every polynomial-time algorithm. It does not measure Infomap's performance on typical data.

## Multiplicative gap

Divide description length by the one-module cost, log N. For arbitrarily small fixed positive slack ε, the two cases below are NP-hard to distinguish.

| Case | Normalized cost |
| --- | --- |
| Some partition with a prescribed number of equally sized modules | At most 100/128 + ε |
| Every partition, even without any restrictions | At least 101/128 − ε |

This rules out a constant factor below 101/100 and an additive error below (1/128 − ε) log N. The same gaps apply to two-dimensional structural entropy. Recorded uniform teleportation at each fixed rational rate below one also admits a constant relative gap, with a rate-dependent factor.

The published source for 1.01 is [Håstad's binary equation gap](https://johanhastad.se/optimalinap.pdf). Using Theorem 1.2 of the September 2026 [direct Max-Cut preprint](https://github.com/openai/math/tree/main/preprints/A-Direct-Proof-of-Optimal-Max-Cut-Hardness-September-23-2026) as a separate input raises the excluded factor to **1.01722**. Neither the preprint nor the Unique Games hypothesis is needed to rule out a PTAS.

Each binary variable gets two square grids. A solution chooses to read the row or the column and groups points by the value it reads. For any partition, including one that splits individual cells, the proof recovers a binary assignment. If the best assignment satisfies fraction κ of the equations, the normalized optimum is within any chosen fixed tolerance of (7 − κ)/8. Expander walks implement the grid tests. Relabelling copies within individual bipartite blocks removes short cycles while preserving the estimates.

## What Lean checks for the multiplicative gap

| Files | Proof |
| --- | --- |
| [Cube](MapEquation/Cube.lean) | Exact 12 versus 10 payoff of Sorkin's parity gadget |
| [Grid](MapEquation/Grid.lean), [Profiles](MapEquation/Profiles.lean) | Logarithmic bound for every pair of grid lines, variance bound and four-test inequality |
| [Tests](MapEquation/Tests.lean), [Rounding](MapEquation/Rounding.lean) | From arbitrary labelled grids to integral assignments by conditional expectations, and the reverse construction |
| [Mixing](MapEquation/Mixing.lean) | Error from a spectral norm bound, uniformly in the number of labels, and composition through the incidence permutation |
| [Relative](MapEquation/Relative.lean), [Regular](MapEquation/Regular.lean) | Full map equation, factor arithmetic, rates from simple regular adjacency lists, balance, and the graph YES and NO inequalities |

**Verification boundary.** The theorems `MapEquation.Grid.graph_yes` and `MapEquation.Grid.graph_no` assume the stated discrepancy between graph edges and ideal sampling. The paper proves this discrepancy by constructing the graphs. Source hardness, concrete expander and clone construction, girth, running time and extensions are hand proofs. The repository does not claim a machine-checked proof of NP-hardness from first principles.

## Cubic graph results

| Graph or walk | Consequence |
| --- | --- |
| Connected, simple, unweighted cubic bipartite graphs | Strong NP-completeness of rational-threshold decision and NP-hardness of a constant additive approximation |
| Same graphs with girth growing at least as fast as half the base-two logarithm of the base-two logarithm of the graph order, up to a constant | Same hardness, including a relative error of order one over the double logarithm |
| Cubic bipartite graphs of uniform strength with two integer edge weights | No multiplicative PTAS unless P = NP. Even a fixed rational threshold can be hard |
| Uniform recorded teleportation at any fixed rational probability strictly between zero and one | Constant additive hardness on the reciprocal directed version of the unweighted family |

The unweighted optimum on the cubic family grows as the double logarithm of their order. The additive gap therefore excludes an FPTAS there. The unweighted cubic case of multiplicative PTAS hardness remains open here. The results concern two levels throughout.

### The cubic argument

Start with the perfect-completeness gap for packing three-vertex paths in subcubic graphs from [Monnot and Toulouse, Theorem 3.5](https://hal.science/hal-00152314/document). Subdivision separates small cycles. Weak edges between copies make all weighted degrees equal. Each resulting vertex, called an atom, is replaced by a block.

A tangent to the entropy of the total exit flow is tight for groups of three whole blocks spanning a strong path. Every other module costs at least **0.0001 extra nats per unit of visit mass** in the resulting lower bound. This includes modules cutting through the blocks. Consequently any partition within an additive error of the benchmark yields a packing whose uncovered fraction is at most 10,000 times that error in nats. The final hardness constant also depends on the source gap.

For unit weights the blocks are cycles linked according to a complete graph minus a matching. A low cut can split few rows. Rounding to intact rows saves more internal edges than it can lose externally. The sufficient sizes are intentionally very large. This is an asymptotic reduction.

### What Lean checks for cubic graphs

The project uses Lean and Mathlib v4.26.0. The central theorem `MapEquation.unweighted` proves an exact factor-to-threshold equivalence and a quantitative NO gap for every wiring satisfying the specified graph conditions. The weighted analogue is `MapEquation.two_weight`.

| File | Proof |
| --- | --- |
| [Subdivision](MapEquation/Subdivision.lean) | Local packing replacement for every free set after the unaffected paths have been fixed |
| [Analytic](MapEquation/Analytic.lean), [Calibration](MapEquation/Calibration.lean), [Separation](MapEquation/Separation.lean) | Tangent at the target flow, rational estimates, scale choice, gap dilution, local charge penalty |
| [Objective](MapEquation/Objective.lean), [Reduction](MapEquation/Reduction.lean) | Expanded map equation, normalization, stability, arbitrary partitions, packing extraction and exact lifts |
| [Cycles](MapEquation/Cycles.lean), [Rows](MapEquation/Rows.lean), [Cubic](MapEquation/Cubic.lean) | Edge cuts of cycle permutations and a matching, row agreement, volume error, port losses and split penalty |
| [DoubleCover](MapEquation/DoubleCover.lean) | A second weighted bipartite realization with just two vertices per atom |
| [Hardness](MapEquation/Hardness.lean) | From matching counts to whole cuts, exact decision equivalence, additive and relative gaps |

**Verification boundary.** Lean takes the prepared atom counts, matching multiplicities, permutation and row adjacency data, and size inequalities as hypotheses. The paper constructs them. The imported source hardness result, full graph construction and its polynomial running time, girth improvement, binary threshold comparison and teleportation extension are hand arguments. The repository does not claim a machine-checked Cook–Levin reduction or a fully formalized NP-completeness theorem.

## Reproduce

```sh
lake exe cache get
lake build
lake env lean Audit.lean
python3 checks/check.py
python3 checks/relative.py
```

The 43 audited declarations use only `propext`, `Classical.choice` and `Quot.sound`. The project has no proof placeholders. [The independent checks](checks/check.py) use the Python standard library and test 73,785 single-edge subdivisions on all labeled subcubic graphs of orders two through six, 16 whole and 1,024 split cuts on a small wiring, and 240 comparisons against direct codebook entropy. The [relative gap checks](checks/relative.py) cover all 101,250 distinct signed profile quadruples on two-by-two grids, exact equality of two 80-by-80 rational kernels, arbitrary split labels and cycle removal. The finite tests use small parameters and play no role in the proofs.

Run `pdflatex relative_gap.tex` and `pdflatex map_equation.tex` twice each in the `paper` directory. The papers give full mathematical arguments and make no claim of established publication priority.
