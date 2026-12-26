# Repository guide

[MapEquation.lean](../MapEquation.lean) imports the proof library. The [Challenge](../Palomar/Challenge.lean) imports Mathlib directly. The [Solution](../Palomar/Solution.lean) imports the library and proves the statements named in the [Comparator configuration](../Palomar/comparator.json). The [metadata](../Palomar/formalization.yaml) identify the source, scope and manuscript labels.

The [results index](results.md) follows the [paper](paper/main.tex) in reading order. The sections below group the Lean modules by mathematical purpose.

## Entropy and trees

| Modules | Content |
| --- | --- |
| [Defs](../MapEquation/Defs.lean) | Objects and hypotheses shared by the entropy, grid, walk and block tests. |
| [Hierarchy](../MapEquation/Hierarchy.lean), [Codebooks](../MapEquation/Codebooks.lean) | Laminar support, least common books, parents, token counts and expansion of the code length. |
| [TailEntropy](../MapEquation/TailEntropy.lean), [Comparison](../MapEquation/Comparison.lean), [Trial](../MapEquation/Trial.lean), [MeanDepth](../MapEquation/MeanDepth.lean) | Finite ranks, expansion, exit charges, trial probabilities and mean path length. |

## Binary equations and grids

| Modules | Content |
| --- | --- |
| [Cube](../MapEquation/Cube.lean), [Grid](../MapEquation/Grid.lean), [Profiles](../MapEquation/Profiles.lean), [Tests](../MapEquation/Tests.lean), [Rounding](../MapEquation/Rounding.lean) | Parity gadget, line statistics, profile inequality, ideal tests and integral rounding. |
| [Mixing](../MapEquation/Mixing.lean), [Relative](../MapEquation/Relative.lean), [Regular](../MapEquation/Regular.lean) | Discrepancy for weighted agreement, relative margins and balanced coordinate partitions on regular graphs. |
| [MassCuts](../MapEquation/MassCuts.lean), [Collision](../MapEquation/Collision.lean), [HierarchicalGap](../MapEquation/HierarchicalGap.lean) | Coarse and fine partitions, bounds on equality of labels and unrestricted decoding. |
| [FlatEmbedding](../MapEquation/FlatEmbedding.lean), [GapTransfer](../MapEquation/GapTransfer.lean), [Ports](../MapEquation/Ports.lean) | Witness as a laminar tree, binary cost tests, representatives and projection inequalities. |

## Cubic two-level codes

| Modules | Content |
| --- | --- |
| [Subdivision](../MapEquation/Subdivision.lean), [Calibration](../MapEquation/Calibration.lean) | Local replacement of a source edge and choice of tangent parameters. |
| [Analytic](../MapEquation/Analytic.lean), [Separation](../MapEquation/Separation.lean), [Objective](../MapEquation/Objective.lean), [Reduction](../MapEquation/Reduction.lean) | Logarithmic estimates, charge separation, partition sums and the packing implication. |
| [Cycles](../MapEquation/Cycles.lean), [Rows](../MapEquation/Rows.lean), [Cubic](../MapEquation/Cubic.lean), [DoubleCover](../MapEquation/DoubleCover.lean) | Cycle and matching geometry, split-module rounding and bipartite wiring. |
| [Hardness](../MapEquation/Hardness.lean) | Specializations to unit and integer edge weights and the combined error budget. |

## Approximation and depth

| Modules | Content |
| --- | --- |
| [Transport](../MapEquation/Transport.lean), [EntropyBounds](../MapEquation/EntropyBounds.lean), [Scales](../MapEquation/Scales.lean) | Trace suffixes, centroid estimates, coding lower bounds and geometric tail sums. |
| [MetricRounding](../MapEquation/MetricRounding.lean), [Approximation](../MapEquation/Approximation.lean), [Candidates](../MapEquation/Candidates.lean) | Radius averaging, conditional expectations and a two-level candidate against an unrestricted reference. |
| [Walk](../MapEquation/Walk.lean), [WalkSeed](../MapEquation/WalkSeed.lean), [WalkSweep](../MapEquation/WalkSweep.lean), [Peeling](../MapEquation/Peeling.lean) | Symmetric chain estimates, return probability, threshold sweeps and successive removals. |
| [Refinement](../MapEquation/Refinement.lean), [WalkScale](../MapEquation/WalkScale.lean), [WalkProgress](../MapEquation/WalkProgress.lean), [Synthesis](../MapEquation/Synthesis.lean) | Construction of pure books, squared rates, conditional linear progress and cost comparison. |
| [Greedy](../MapEquation/Greedy.lean), [Depth](../MapEquation/Depth.lean), [CubeProfile](../MapEquation/CubeProfile.lean) | Preserving a size-constrained cut, cycle arities and weighted hypercube inequalities. |

## Reproduction

[Verification](verification.md) describes the [axiom audit](../scripts/Audit.lean), [statement checks](../scripts/check_sync.py), [independent calculations](../scripts/checks/) and [paper build](../scripts/paper.sh). The manuscript separates [sections](paper/sections/) from the [bibliography](paper/references.tex). The [grid diagram](figures/grid.svg) has a [vector PDF](paper/figures/grid.pdf) for the paper.
