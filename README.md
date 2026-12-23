# Hardness of the two-level map equation

[Read the paper](paper/map_equation.pdf) · [LaTeX source](paper/map_equation.tex) · [Main Lean theorems](MapEquation/Hardness.lean) · [Axiom audit](Audit.lean)

How close can an algorithm always get to the shortest description of a random walk? The reduction in this paper shows that even a fixed positive error in bits per step can be NP-hard to achieve. The graph can have exactly three neighbors per vertex, equal edge weights, and no short cycles.

This is a worst-case result for the ordinary two-level objective over **all** partitions. It does not measure the performance of Infomap on typical data.

## Results

| Graph or walk | Consequence |
| --- | --- |
| Connected, simple, unweighted cubic bipartite graphs | Strong NP-completeness of rational-threshold decision and NP-hardness of a constant additive approximation |
| Same graphs with girth growing at least as fast as half the base-two logarithm of the base-two logarithm of the graph order, up to a constant | Same hardness, including a relative error of order one over the double logarithm |
| Cubic bipartite graphs of uniform strength with two integer edge weights | No multiplicative PTAS unless P = NP. Even a fixed rational threshold can be hard |
| Uniform recorded teleportation at any fixed rational probability strictly between zero and one | Constant additive hardness on the reciprocal directed version of the unweighted family |

The unweighted optimum on the constructed graphs grows as the double logarithm of their order. The additive gap therefore excludes an FPTAS there. Whether a multiplicative PTAS exists on that class remains open here. The results concern two levels throughout.

## The argument

Start with the perfect-completeness gap for packing three-vertex paths in subcubic graphs from [Monnot and Toulouse, Theorem 3.5](https://hal.science/hal-00152314/document). Subdivision separates small cycles. Weak edges between copies make all weighted degrees equal. Each resulting vertex, called an atom, is replaced by a block.

A tangent to the entropy of the total exit flow is tight for groups of three whole blocks spanning a strong path. Every other module costs at least **0.0001 extra nats per unit of visit mass** in the resulting lower bound. This includes modules cutting through the blocks. Consequently any partition within an additive error of the benchmark yields a packing whose uncovered fraction is at most 10,000 times that error in nats. The final hardness constant also depends on the source gap.

For unit weights the blocks are cycles linked according to a complete graph minus a matching. A low cut can split few rows. Rounding to intact rows saves more internal edges than it can lose externally. The sufficient sizes are intentionally very large. This is an asymptotic reduction.

## What Lean checks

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
```

The 19 audited declarations use only `propext`, `Classical.choice` and `Quot.sound`. The project has no proof placeholders. [The independent checks](checks/check.py) use the Python standard library and test 73,785 single-edge subdivisions on all labeled subcubic graphs of orders two through six, 16 whole and 1,024 split cuts on a small wiring, and 240 comparisons against direct codebook entropy. The finite tests use small parameters and play no role in the proofs.

Compile the paper with `pdflatex map_equation.tex` twice in the `paper` directory. The paper gives the literature comparison and full mathematical proofs. It makes no claim of established publication priority.
