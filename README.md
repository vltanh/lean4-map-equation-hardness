# Hardness of the hierarchical and two-level map equations

**No multiplicative PTAS exists for the unrestricted hierarchical map equation on general unweighted graphs unless P = NP.** Every fixed factor strictly below **1.01** is NP-hard, even on connected, simple, unweighted bipartite expanders of logarithmic girth. This holds for every sufficiently large fixed degree, with the degree threshold depending on the requested factor.

- [Unrestricted hierarchy paper](paper/hierarchical.pdf) · [LaTeX](paper/hierarchical.tex) · [Lean lower bound](MapEquation/HierarchicalGap.lean) · [Lean witness](MapEquation/FlatEmbedding.lean)
- [Grid reduction and graph construction](paper/relative_gap.pdf) · [LaTeX](paper/relative_gap.tex) · [Graph-level Lean theorems](MapEquation/Regular.lean)
- [Cubic graph paper](paper/map_equation.pdf) · [LaTeX](paper/map_equation.tex) · [Cubic Lean theorems](MapEquation/Hardness.lean)
- [Axiom audit](Audit.lean) · [Tree checks](checks/hierarchy.py) · [Grid checks](checks/relative.py)

The guarantee concerns the ordinary first-order map equation with the full stationary entropy included. Each vertex appears once. An algorithm may choose any number of levels and modules, including branches of different depths. The result is a worst-case limitation and makes no prediction about Infomap's performance on typical data.

## One gap for all depths

Divide description length by the one-module cost, log N. For arbitrarily small fixed positive slack ε, the two cases below are NP-hard to distinguish.

| Case | Normalized cost |
| --- | --- |
| Some balanced flat partition with a prescribed number of modules | At most 100/128 + ε |
| Every hierarchy, with arbitrary depth and branching | At least 101/128 − ε |

Even an algorithm allowed to return any hierarchy cannot guarantee a factor below 101/100 compared with the best flat code. The gap also excludes every fixed additive error a log N with a < 1/128. The threshold problem in bits is strongly NP-complete even with integer thresholds. Recorded uniform teleportation at any fixed rational rate below one retains a rate-dependent relative gap.

The same 101/100 obstruction holds for structural entropy over arbitrary coding trees and over binary trees. The binary refinement argument applies specifically to structural entropy. The unweighted cubic case remains open for multiplicative hardness.

The published source for 1.01 is [Håstad's binary equation gap](https://johanhastad.se/optimalinap.pdf). Using Theorem 1.2 of the September 2026 [direct Max-Cut preprint](https://github.com/openai/math/tree/main/preprints/A-Direct-Proof-of-Optimal-Max-Cut-Hardness-September-23-2026) as a separate input raises the excluded factor to **1.01722**. Neither the preprint nor the Unique Games hypothesis is needed to rule out a PTAS.

## Why deeper hierarchies cannot close the gap

For a random edge, consider the smallest module containing both endpoints. Its size controls the leading cost of describing the step. On a regular graph with normalized spectral gap at least γ in (0,1], the full hierarchical map cost is at least the average log size of that module minus (1 + log(1/γ)) nats, independent of depth.

Cut the tree twice by module size. The coarser partition recovers a binary assignment for the grid reduction. The finer one limits the additional savings of tiny modules. This gives the lower bound on every hierarchy. The balanced flat partition already supplies the upper bound.

The paper also gives an independent pruning result. On regular expander families with fixed positive gap, the two optimal costs for structural entropy and the hierarchical map equation differ by O(√log N), so their ratio tends to one.

## What Lean checks for arbitrary hierarchies

| Files | Proof |
| --- | --- |
| [Hierarchy](MapEquation/Hierarchy.lean), [Codebooks](MapEquation/Codebooks.lean) | Finite laminar families, parent selection, per-step symbol counts and exact equality with the sum of the codebook entropies |
| [TailEntropy](MapEquation/TailEntropy.lean), [Comparison](MapEquation/Comparison.lean) | Finite rank inequality with ties and zero weights, tree-level upper and lower comparisons with structural entropy |
| [MassCuts](MapEquation/MassCuts.lean), [Collision](MapEquation/Collision.lean) | Partitions at mass thresholds, the two-cut inequality, collision estimates and decoding |
| [HierarchicalGap](MapEquation/HierarchicalGap.lean), [FlatEmbedding](MapEquation/FlatEmbedding.lean) | A single integral assignment for the two lower bounds, unrestricted-depth soundness and an explicit depth-two witness of unchanged cost |

**Verification boundary.** The theorem `MapEquation.Hier.hierarchy_no` assumes expansion and collision estimates at two cuts. The theorem `MapEquation.Hier.hierarchy_yes` uses the flat witness discrepancy. The papers give the construction that establishes those estimates. The complexity inputs, parameter choices, running time, integer threshold argument, all-scale estimate, pruning and teleportation extensions are hand proofs.

## The underlying grid reduction

Each binary variable gets two square grids. A solution chooses to read the row or the column and groups points by the value it reads. For any partition, including one that splits individual cells, the proof recovers a binary assignment. If the best assignment satisfies fraction κ of the equations, the normalized optimum is within any chosen fixed tolerance of (7 − κ)/8. Expander walks implement the grid tests. Relabelling copies within individual bipartite blocks removes short cycles while preserving the estimates.

### What Lean checks for the grid reduction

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
python3 checks/hierarchy.py
```

The 67 audited declarations use only `propext`, `Classical.choice` and `Quot.sound`. The project has no proof placeholders. [The independent checks](checks/check.py) use the Python standard library and test 73,785 single-edge subdivisions on all labeled subcubic graphs of orders two through six, 16 whole and 1,024 split cuts on a small wiring, and 240 comparisons against direct codebook entropy. The [relative gap checks](checks/relative.py) cover all 101,250 distinct signed profile quadruples on two-by-two grids, exact equality of two 80-by-80 rational kernels, arbitrary split labels and cycle removal. The [hierarchy checks](checks/hierarchy.py) compare direct codebook entropies, edge accounting and structural bounds on all 172,813 pairs of connected labelled simple graphs and reduced trees through five vertices. The finite tests use small parameters and play no role in the proofs.

Run `pdflatex hierarchical.tex`, `pdflatex relative_gap.tex` and `pdflatex map_equation.tex` twice each in the `paper` directory. The papers give full mathematical arguments and make no claim of established publication priority.
