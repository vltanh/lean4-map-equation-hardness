# Approximating the map equation on graphs with unrestricted hierarchies

[Paper](paper/map_equation_unified.pdf) · [LaTeX](paper/map_equation_unified.tex) · [Main Lean theorem](MapEquation/Synthesis.lean) · [Declaration audit](Audit.lean) · [Walk implementation](checks/walk.py)

**A deterministic polynomial-time algorithm achieves an O(√log n) approximation on every simple unweighted graph.** If the best hierarchy costs L nats, the algorithm returns a pure hierarchy of cost O(√(L log n)) with O(1 + log log n) levels. The benchmark permits mixed books, arbitrary branching and arbitrary depth.

Whether a polynomial-time **constant factor** exists remains open, even on connected cubic bipartite graphs. Every fixed factor below 101/100 is NP-hard on that class. The gap rules out a PTAS unless P = NP.

## Main results

| Question | Conclusion | Paper |
|---|---|---|
| How close can we get in polynomial time? | O(√((log n)/L)) on general graphs. On regular graphs the returned cost is at most 7 + 3500√(L log₂ n). | Theorem 1.1, Section 9 |
| What is equivalent to finding a constant factor? | The unrestricted problem on connected cubic bipartite graphs, general structural entropy, and minimum logarithmic arrangement all have the same answer. | Theorem 1.2, Sections 7–8 |
| Where is a constant factor known? | Efficient strongly sublinear balanced separators suffice. For minimum degree at least three and girth g ≥ 4 the factor is O(√((log n)/g)), constant at logarithmic girth. | Section 7, Corollary 9.2 |
| What if we preserve the best cut at one size limit? | On cubic graphs, for connected parts, the sharp worst-case loss is Θ(log n / log log n). Even a unique optimal cut can force this loss. | Theorem 10.1 |
| What if we can choose among cuts within a factor 1 + ε of optimal? | The best extension has worst-case loss Θ(1/ε) as ε tends to zero. The existence proof uses an optimal hierarchy. | Theorem 10.2 |
| How much depth is necessary? | Θ(log log n) in the worst case, even on cubic bipartite graphs. Cycles need log-star n levels up to an additive constant. | Theorems 12.1–12.2 |
| Where does hardness begin? | Exact optimization in maximum degree two. Every fixed regular degree ≥ 3 has the 101/100 hardness gap, even for bipartite expanders of logarithmic girth. | Theorem 1.3, Sections 11, 13–18 |

## How the algorithm works

At each size limit k, run lazy walks on the remaining vertices. Sort their probabilities and remove a set of size at most 4k⁵ with a small boundary. If the best partition with parts of size at most k cuts a fraction p of the edges, the computed partition cuts at most 28√p. This uses the small-set expansion method of [Oveis Gharan and Trevisan](https://arxiv.org/abs/1204.2021) and [Kwok and Lau](https://arxiv.org/abs/1204.4666).

Start afresh at each size 2, 4, 16, 256, … below n. At each level intersect the current partition with all coarser ones. Each distinct class becomes one book. This allows a later cut to split an earlier group. Section 10 proves why this freedom matters.

For a d-regular graph let cᵢ be the observed crossing fraction at size 2^(2^i). Write C = Σ 2ⁱcᵢ and Z = Σ 2ⁱcᵢ². The computation gives both sides of the comparison in nats.

**max{ln 2, ln d, Z / 84672} ≤ L ≤ returned cost ≤ 1 + 8 ln 2 + 12 (ln 2) C.**

The main unresolved step is to control the sum of rates directly. For example, with q the preceding cut rate, a bound of q/4 + A p at each size for an absolute A would suffice, allowing a fixed polynomial increase in the size limit. Proposition 9.3 proves such progress under an internal cut condition on the successive blocks. Cubic degree alone gives no such condition for an arbitrary partition.

## Two levels and hardness

Theorem 6.3 gives a two-level output with ratio O(log n / log log n) against the unrestricted optimum. At sufficiently large fixed degree, Theorem 13.1 distinguishes a balanced two-level witness of normalized cost at most 100/128 + ε from instances where every hierarchy costs at least 101/128 − ε. The normalization divides by the one-book cost. The transfer to cubic graphs uses three levels in the low-cost case.

The 101/100 threshold uses [Håstad’s published gap](https://johanhastad.se/optimalinap.pdf). Section 18 separately derives 1.01722 using Theorem 1.2 of the [direct Max-Cut preprint](https://github.com/openai/math/tree/main/preprints/A-Direct-Proof-of-Optimal-Max-Cut-Hardness-September-23-2026). The published source suffices for the no-PTAS result.

For the **two-level objective on unweighted cubic bipartite graphs**, Sections 19–24 prove strong NP-completeness and an additive hardness gap. A fixed relative gap for that restricted objective remains open here. The paper also treats two integer weights and recorded teleportation.

## What Lean verifies

The main declaration is [`MapEquation.Refinement.walk_code`](MapEquation/Synthesis.lean). It compares actual codebook entropy with the cost of a reference tree on the same regular graph. Its inputs include the centroid certificate, residual chains, reference boundary budgets, sweep comparisons and edge counts. The theorem derives the per-scale estimate, the codebook bound and the observable lower certificate. Section 25 details the hypotheses.

| Paper | Lean entry points |
|---|---|
| Tree model and entropy | [Hierarchy](MapEquation/Hierarchy.lean), [Codebooks](MapEquation/Codebooks.lean), [Comparison](MapEquation/Comparison.lean) |
| Centroid comparison, two-level algorithm and projection | [Transport](MapEquation/Transport.lean), [Candidates](MapEquation/Candidates.lean), [Ports](MapEquation/Ports.lean) |
| Walk mass, sweep sets and removal accounting | [Walk](MapEquation/Walk.lean), [WalkSeed](MapEquation/WalkSeed.lean), [WalkSweep](MapEquation/WalkSweep.lean), [Peeling](MapEquation/Peeling.lean) |
| Construction, purity, depth, exits and approximation | [Refinement](MapEquation/Refinement.lean), [WalkScale](MapEquation/WalkScale.lean), [WalkProgress](MapEquation/WalkProgress.lean), [Synthesis](MapEquation/Synthesis.lean) |
| Prescribed partitions and depth lower bounds | [Greedy](MapEquation/Greedy.lean), [Depth](MapEquation/Depth.lean), [CubeProfile](MapEquation/CubeProfile.lean) |
| Hardness estimates and witnesses | [Regular](MapEquation/Regular.lean), [HierarchicalGap](MapEquation/HierarchicalGap.lean), [FlatEmbedding](MapEquation/FlatEmbedding.lean), [Hardness](MapEquation/Hardness.lean) |

The paper supplies the construction of the input certificates, graph reductions, external complexity results and running-time proofs. The formalization does not establish end-to-end NP-hardness or polynomial running time.

## Reproduce

Use Lean and Mathlib v4.26.0 as pinned in the project. The audit checks all 207 listed declarations and permits only `propext`, `Classical.choice` and `Quot.sound`.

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

The walk tests include all 41,209 ordered pairs of partitions of K₃,₃, 25,984 port comparisons, 514 subcubic graphs and integer walk estimates on a 128-vertex graph with a two-edge cut. The tree and centroid tests each cover 172,813 graph–tree pairs. The degree-two tests compare against exhaustive enumeration through seven vertices.

Build the paper by running `pdflatex -interaction=nonstopmode -halt-on-error map_equation_unified.tex` three times in `paper/`.

The [consolidated paper](paper/map_equation_unified.pdf) supersedes the earlier [hierarchy](paper/hierarchical.pdf), [grid](paper/relative_gap.pdf) and [cubic](paper/map_equation.pdf) manuscripts. The older files remain available for existing links.
