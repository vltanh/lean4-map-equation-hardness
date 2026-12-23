# Hardness and approximation of the map equation for two-level and hierarchical codes

[Paper](paper/map_equation_unified.pdf) · [LaTeX](paper/map_equation_unified.tex) · [Hierarchical gap in Lean](MapEquation/GapTransfer.lean) · [Cubic two-level gap in Lean](MapEquation/Hardness.lean) · [Approximation in Lean](MapEquation/Synthesis.lean) · [Audit](Audit.lean)

**Even on connected unweighted cubic bipartite graphs, it is NP-hard to approximate the unrestricted hierarchical map equation within any fixed factor strictly below 1.01.** The hard graphs can be expanders of logarithmic girth. The lower bound covers every hierarchy, including trees of arbitrary depth and branching. It applies to the full description length in bits per step.

On general unweighted graphs, **neither the two-level nor the unrestricted objective admits a multiplicative PTAS unless P = NP**. The distinction between the two problems matters when every vertex has exactly three neighbors.

## Hardness results

| Objective and input | Result | Paper |
|---|---|---|
| Unrestricted, maximum degree at most two | Exact polynomial-time algorithm | Theorem 1.1, Section 17 |
| Unrestricted, every fixed regular degree ≥ 3 | NP-hard for every fixed factor below 101/100. Strong NP-completeness even for integer thresholds in bits. | Theorem 1.1, Sections 4–10 |
| Two levels, general unweighted graphs | Every fixed factor below 101/100 is NP-hard, even if the algorithm may output a deeper hierarchy. The regular degree can be fixed for each factor. | Theorems 1.2 and 4.1 |
| Two levels, unweighted cubic bipartite graphs | Strong NP-completeness, a constant additive gap in bits and hardness at ratio 1 + c / log₂ log₂ n for some c > 0. This excludes an FPTAS unless P = NP. A fixed relative gap remains open. | Theorem 11.1, Sections 12–16 |
| Two levels, cubic bipartite graphs with two integer weights and equal strengths | A constant relative gap, with NP-hardness even for a fixed rational threshold | Theorem 11.2 |
| Structural entropy and minimum logarithmic arrangement | The same 101/100 hardness threshold at each fixed regular degree ≥ 3 | Section 10 |

### Why two reductions are needed

The first reduction encodes a Boolean choice by a row or column of a grid. At sufficiently large fixed degree, it is NP-hard to distinguish these cases for arbitrarily small fixed ε.

- A balanced two-level code costs at most (100/128 + ε) log n.
- Every hierarchy costs at least (101/128 − ε) log n.

Two cuts through the hierarchy bound how much deeper codebooks can save. Replacing each vertex by a block reduces the degree to three and preserves the ratio. The low-cost witness now uses **three levels**. This still rules out an algorithm with unrestricted output that need only compete with the best three-level code.

The second reduction encodes a packing of disjoint three-vertex paths. It works directly with two-level partitions on cubic graphs. On its unweighted instances the optimum grows as log₂ log₂ n + O(1) bits, so its constant additive gap gives a shrinking relative gap. With two weights the optimum stays bounded.

The 101/100 threshold uses [Håstad’s published gap](https://johanhastad.se/optimalinap.pdf). Section 10.2 separately obtains hardness up to 1.01722 using Theorem 1.2 of the [direct Max-Cut preprint](https://github.com/openai/math/tree/main/preprints/A-Direct-Proof-of-Optimal-Max-Cut-Hardness-September-23-2026). The published source suffices for the no-PTAS result.

Sections 10.5 and 16 also treat recorded uniform teleportation.

## Approximation algorithms and their limits

**A deterministic polynomial-time algorithm achieves an O(√log n) approximation on every simple unweighted graph.** If the best hierarchy costs L nats, the algorithm returns a pure hierarchy of cost O(√(L log n)) with O(1 + log log n) levels. The benchmark permits mixed books, arbitrary branching and arbitrary depth.

Whether a polynomial-time **constant factor** exists remains open, even on connected cubic bipartite graphs.

| Question | Conclusion | Paper |
|---|---|---|
| How close can we get in polynomial time? | O(√((log n)/L)) on general graphs. On regular graphs the returned cost is at most 7 + 3500√(L log₂ n). | Theorem 1.3, Section 22 |
| What is equivalent to finding a constant factor? | The unrestricted problem on connected cubic bipartite graphs, general structural entropy, and minimum logarithmic arrangement all have the same answer. | Theorem 1.4, Sections 9 and 21 |
| Where is a constant factor known? | Efficient strongly sublinear balanced separators suffice. For minimum degree at least three and girth g ≥ 4 the factor is O(√((log n)/g)), constant at logarithmic girth. | Section 21, Corollary 22.2 |
| What if we preserve the best cut at one size limit? | On cubic graphs, for connected parts, the sharp worst-case loss is Θ(log n / log log n). Even a unique optimal cut can force this loss. | Theorem 23.1 |
| What if we can choose among cuts within a factor 1 + ε of optimal? | The best extension has worst-case loss Θ(1/ε) as ε tends to zero. The existence proof uses an optimal hierarchy. | Theorem 23.2 |
| How much depth is necessary? | Θ(log log n) in the worst case, even on cubic bipartite graphs. Cycles need log-star n levels up to an additive constant. | Theorems 24.1–24.2 |

Theorem 20.3 gives a two-level output with ratio O(log n / log log n) against the unrestricted optimum.

### How the walk algorithm works

At each size limit k, run lazy walks on the remaining vertices. Sort their probabilities and remove a set of size at most 4k⁵ with a small boundary. If the best partition with parts of size at most k cuts a fraction p of the edges, the computed partition cuts at most 28√p. This uses the small-set expansion method of [Oveis Gharan and Trevisan](https://arxiv.org/abs/1204.2021) and [Kwok and Lau](https://arxiv.org/abs/1204.4666).

Start afresh at each size 2, 4, 16, 256, … below n. At each level intersect the current partition with all coarser ones. Each distinct class becomes one book. This allows a later cut to split an earlier group. Section 23 proves why this freedom matters.

For a d-regular graph let cᵢ be the observed crossing fraction at size 2^(2^i). Write C = Σ 2ⁱcᵢ and Z = Σ 2ⁱcᵢ². The computation gives both sides of the comparison in nats.

**max{ln 2, ln d, Z / 84672} ≤ L ≤ returned cost ≤ 1 + 8 ln 2 + 12 (ln 2) C.**

The main unresolved step is to control the sum of rates directly. For example, with q the preceding cut rate, a bound of q/4 + A p at each size for an absolute A would suffice, allowing a fixed polynomial increase in the size limit. Proposition 22.3 proves such progress under an internal cut condition on the successive blocks. Cubic degree alone gives no such condition for an arbitrary partition.

## What Lean verifies

For the hierarchical reduction, [GapTransfer.lean](MapEquation/GapTransfer.lean) connects the two promise cases to the entropy of the actual returned codebooks. All names below are in the namespace `MapEquation`.

| Declaration | Verified implication |
|---|---|
| `Hier.GridInstance.witness` and `soundness` | The same collision discrepancy and expansion hypotheses give a balanced witness in the low-cost case and a lower bound for every tree in the high-cost case. |
| `Hier.GridInstance.distinguish` | For each factor strictly below 101/100, a sufficiently accurate output compared with the balanced witnesses decides the promised binary instance. |
| `Hier.GridInstance.distinguish_lift` | The decision test survives degree reduction given the projected tree inequality, expansion, block overhead and comparison with the lifted witnesses. |
| [Reduces.distinguish](MapEquation/Hardness.lean) | Given the path-packing promise and prepared reduction, a returned two-level partition meeting the combined additive and relative error bound decides the promise. |
| [Refinement.walk_code](MapEquation/Synthesis.lean) | From the centroid certificate, residual chains, sweep comparisons and counts, the proof bounds the output codebook entropy against a reference tree and derives the observable lower certificate. |

Section 25 states the hypotheses and separates the finite Lean implications from the proofs of graph construction, source hardness, certificate construction, exact decision complexity and running time in the paper. The formalization does not establish end-to-end NP-hardness or polynomial running time.

### Supporting proofs

| Paper | Lean entry points |
|---|---|
| Hardness estimates and witnesses | [Regular](MapEquation/Regular.lean), [HierarchicalGap](MapEquation/HierarchicalGap.lean), [FlatEmbedding](MapEquation/FlatEmbedding.lean), [Hardness](MapEquation/Hardness.lean) |
| Tree model and entropy | [Hierarchy](MapEquation/Hierarchy.lean), [Codebooks](MapEquation/Codebooks.lean), [Comparison](MapEquation/Comparison.lean) |
| Centroid comparison, two-level algorithm and projection | [Transport](MapEquation/Transport.lean), [Candidates](MapEquation/Candidates.lean), [Ports](MapEquation/Ports.lean) |
| Walk mass, sweep sets and removal accounting | [Walk](MapEquation/Walk.lean), [WalkSeed](MapEquation/WalkSeed.lean), [WalkSweep](MapEquation/WalkSweep.lean), [Peeling](MapEquation/Peeling.lean) |
| Construction, purity, depth, exits and approximation | [Refinement](MapEquation/Refinement.lean), [WalkScale](MapEquation/WalkScale.lean), [WalkProgress](MapEquation/WalkProgress.lean), [Synthesis](MapEquation/Synthesis.lean) |
| Prescribed partitions and depth lower bounds | [Greedy](MapEquation/Greedy.lean), [Depth](MapEquation/Depth.lean), [CubeProfile](MapEquation/CubeProfile.lean) |

## Reproduce

Use Lean and Mathlib v4.26.0 as pinned in the project. The audit checks all 216 listed declarations and permits only `propext`, `Classical.choice` and `Quot.sound`.

```sh
lake exe cache get
lake build
python3 checks/audit.py
# For the individual axiom reports
lake env lean Audit.lean
```

Run the independent tests with Python 3.10 or newer. Only the LP demonstration needs NumPy and SciPy.

```sh
python3 checks/check.py
python3 checks/relative.py
python3 checks/hierarchy.py
python3 checks/centroid.py
python3 checks/degree_two.py
python3 checks/walk.py
python3 checks/approximation.py
```

The hardness tests check the parity gadget, 101,250 signed profile combinations, 480 exact margin and threshold examples, and 73,785 edge subdivisions. The walk tests include all 41,209 ordered pairs of partitions of K₃,₃, 25,984 port comparisons, 514 subcubic graphs and integer walk estimates on a 128-vertex graph with a two-edge cut. The tree and centroid tests each cover 172,813 graph–tree pairs. The degree-two tests compare against exhaustive enumeration through seven vertices.

Build the paper by running `pdflatex -interaction=nonstopmode -halt-on-error map_equation_unified.tex` three times in `paper/`.

The [consolidated paper](paper/map_equation_unified.pdf) supersedes the earlier [hierarchy](paper/hierarchical.pdf), [grid](paper/relative_gap.pdf) and [cubic](paper/map_equation.pdf) manuscripts. The older files remain available for existing links.
