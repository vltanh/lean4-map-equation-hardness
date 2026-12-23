# Approximating the map equation on graphs with unrestricted hierarchies

[Consolidated AMS-style paper](paper/map_equation_unified.pdf) · [LaTeX](paper/map_equation_unified.tex) · [Lean declarations](Audit.lean) · [Small-instance algorithm](checks/approximation.py)

**Does a polynomial-time constant-factor approximation exist on general unweighted graphs? This remains open.** The paper gives a deterministic polynomial-time **O(log n / log log n)** approximation to the unrestricted optimum. Its output needs only two levels. A constant-factor algorithm must sometimes use more levels, even on cubic bipartite inputs.

| Question | Result | Paper |
|---|---|---|
| General graphs | A sublogarithmic approximation. A constant factor exists exactly when one exists for minimum logarithmic arrangement, for structural entropy, or for the hierarchical map equation on connected cubic bipartite graphs. | Theorems 1.1 and 1.2 |
| Classes with efficient strongly sublinear balanced vertex separators | Constant factor, including planar graphs and all fixed-minor-free classes | Section 7 |
| How many levels are necessary for a constant factor? | Θ(log log n) in the worst case, even at degree three. Given a code, one can reduce its depth to this order at a constant loss. On cycles the threshold is log-star n up to an additive constant. | Theorems 16.1 and 16.2 |
| Maximum degree two | Exact polynomial-time optimization on paths, cycles and their disjoint unions | Section 15 |
| Every fixed regular degree at least three | Every fixed factor strictly below 101/100 is NP-hard, even for bipartite expanders of logarithmic girth. A three-level YES witness suffices. The same gap holds for structural entropy and minimum logarithmic arrangement. | Theorem 1.3 and Section 14 |
| Two-level objective | No PTAS at sufficiently large fixed degree. For unweighted cubic graphs there is an additive gap. Whether the latter extends to a fixed relative gap with only two levels remains open here. | Sections 8–13 and 17–22 |

The objective is the ordinary first-order map equation with the full stationary entropy. Vertices occur once. In a hierarchy, arities and depths can vary. The approximation and hardness guarantees cover both mixed and pure books.

## The general-graph argument

Weight the terminal leaves of the book tree by their degrees and split the tree at centroids. A step separated at a centroid uses its book in the original code. At a fixed volume scale the pieces have disjoint leaf sets. These two facts control the expected logarithm of the volume at separation. No expansion hypothesis is needed. For an input code of cost L nats the new structural entropy is at most L + 2 log(8L + 34). In particular the two optimal costs have ratio tending to one on any simple unweighted graph sequence on which either optimum diverges.

Apply a metric LP to bound the size of each component at doubly exponential scales. Summing the optimal cut fractions with weights equal to the logarithms of the size limits gives a quantity comparable to the map optimum after adding one. The algorithm can select a single scale and obtain the sublogarithmic bound. Section 6 shows why the corresponding sum of LP values alone cannot certify a constant factor.

The paper also gives a matching upper and lower bound on the required depth. The lower bound uses a cube with direction-dependent numbers of matchings and a projection through ported blocks. The upper bound follows from an ordered tree and a geometric sequence of retained levels. This conversion assumes an input code of known quality.

## Formal verification

[Section 23](paper/map_equation_unified.pdf) states the proof boundary. Lean checks finite mathematical estimates with explicit hypotheses. Graph constructions, generation of the centroid and rounding data, running-time analysis, reductions from external hardness theorems, and the full algorithms are hand proofs. The repository makes no claim of an end-to-end formalization of NP-hardness or the approximation algorithm.

| New files | Checked statements |
|---|---|
| [Transport](MapEquation/Transport.lean), [EntropyBounds](MapEquation/EntropyBounds.lean) | Code path telescoping, entropy estimates, count budgets by scale, centroid bounds from finite data and full two-level cost from class counts |
| [Scales](MapEquation/Scales.lean), [MetricRounding](MapEquation/MetricRounding.lean) | Weighted tail sum, selection and refinement, harmonic estimate, radius averaging, choice of center |
| [Approximation](MapEquation/Approximation.lean), [Candidates](MapEquation/Candidates.lean) | The finite approximation estimate and its specialization to the full cost. The theorem flat_sublog uses a centroid certificate and separator guarantees at the candidate scales. |
| [Ports](MapEquation/Ports.lean) | Simultaneous representatives, changed-port count, projection inequality, lift identity, gap arithmetic and monotonicity in cut counts |
| [Depth](MapEquation/Depth.lean), [CubeProfile](MapEquation/CubeProfile.lean) | Iterated logarithms and arities, geometric mean on a path, the depth obstruction, binary mixing and the cube direction budget |

## Earlier manuscripts

The consolidated paper supersedes the separate [hierarchy](paper/hierarchical.pdf), [grid](paper/relative_gap.pdf) and [cubic](paper/map_equation.pdf) drafts. They are retained to preserve earlier links. Their open questions reflect the state at the time of writing.


## One gap for all depths

Divide description length by the one-module cost, log N. For arbitrarily small fixed positive slack ε, the two cases below are NP-hard to distinguish.

| Case | Normalized cost |
| --- | --- |
| Some balanced flat partition with a prescribed number of modules | At most 100/128 + ε |
| Every hierarchy, with arbitrary depth and branching | At least 101/128 − ε |

Even an algorithm allowed to return any hierarchy cannot guarantee a factor below 101/100 compared with the best flat code. The gap also excludes every fixed additive error a log N with a < 1/128. The threshold problem in bits is strongly NP-complete even with integer thresholds. Recorded uniform teleportation at any fixed rational rate below one retains a rate-dependent relative gap.

The same 101/100 obstruction holds for structural entropy over arbitrary coding trees and over binary trees. The binary refinement argument applies specifically to structural entropy. This particular flat witness uses high degree. The degree reduction for unrestricted hierarchies adds a third level.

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
python3 checks/centroid.py
python3 checks/degree_two.py
# The LP demonstration additionally needs numpy and scipy
python3 checks/approximation.py
```

The 112 audited declarations use only `propext`, `Classical.choice` and `Quot.sound`. The project has no proof placeholders. [The independent checks](checks/check.py) use the Python standard library and test 73,785 single-edge subdivisions on all labeled subcubic graphs of orders two through six, 16 whole and 1,024 split cuts on a small wiring, and 240 comparisons against direct codebook entropy. The [relative gap checks](checks/relative.py) cover all 101,250 distinct signed profile quadruples on two-by-two grids, exact equality of two 80-by-80 rational kernels, arbitrary split labels and cycle removal. The [hierarchy checks](checks/hierarchy.py) compare direct codebook entropies, edge accounting and structural bounds on all 172,813 pairs of connected labelled simple graphs and reduced trees through five vertices. The finite tests use small parameters and play no role in the proofs.

The [centroid checks](checks/centroid.py) construct the decomposition and test capacities, charge suffixes, volume budgets and direct code costs on all 172,813 graph–tree pairs. The [degree-two checks](checks/degree_two.py) compare exact optimization with exhaustive search through seven vertices. The [LP demonstration](checks/approximation.py) uses numerical LP solutions and exact conditional expectations on the resulting balls. It checks 2,264 instances against exhaustive separators.

Build the consolidated paper by running `pdflatex map_equation_unified.tex` three times in the paper directory.
