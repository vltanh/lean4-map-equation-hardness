# Hardness and approximation of the map equation, in Lean 4

[![Lean Action CI](https://github.com/vltanh/lean4-map-equation-hardness/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/vltanh/lean4-map-equation-hardness/actions/workflows/lean.yml?query=branch%3Amain)

How much can a hierarchy save when it describes a random walk? Even on connected cubic bipartite expanders of logarithmic girth, finding a code within any fixed factor below **101/100** of optimal is NP-hard. The lower bound covers mixed codebooks of arbitrary depth. On paths and cycles an exact polynomial algorithm suffices.

On every simple unweighted graph a deterministic algorithm returns a pure code with at most $1+\lceil\log_2\log_2 n\rceil$ levels and an $O(\sqrt{\log n})$ approximation guarantee. Whether a constant factor is possible remains open.

[Manuscript (PDF)](docs/paper/main.pdf) · [AMS LaTeX](docs/paper/main.tex) · [Results and proof scope](docs/results.md) · [Prior work](docs/prior-work.md)

![Two marked points on grids share label two because the first board reads the row and the second reads the column.](docs/figures/grid.svg)

*An equation with sign one tests opposite axes. A matching row and column force the same label even when the other coordinates vary independently.*

## Definitions

Take a uniform directed edge $(X,Y)$ and let $J$ be the lowest book shared by its endpoints. For book $v$, let $m_v$ be the stationary mass of its vertices, $e_v$ its exit probability per step and $d_v=\Pr(J=v)$. With stationary entropy $H$ and $f(x)=x\ln x$ extended by $f(0)=0$, the full costs in nats are

$$
L=H+\sum_v \bigl(f(2e_v+d_v)-2f(e_v)\bigr),\qquad S=H+\mathbb E\ln m_J.
$$

Here $L$ is the map equation and $S$ is structural entropy. A flat code has an index book and a book for each module. A mixed book can name vertices and other books. Depth counts the books on a path, including the root.

[Definitions](MapEquation/Defs.lean) · [Codebook identity](MapEquation/Codebooks.lean) · [Trial probabilities](MapEquation/Trial.lean)

## Results

| Problem | Manuscript result |
| --- | --- |
| Unrestricted hierarchies | Hardness below $101/100$ at every fixed regular degree $d\ge3$. Strong NP-completeness even for integer thresholds in bits. |
| Two levels on general unweighted graphs | The same gap at sufficiently large fixed degree. Even a deeper output must pay the lower bound. |
| Two levels on unweighted cubic bipartite graphs | Strong NP-completeness, a constant additive gap and hardness at $1+c/\log_2\log_2 n$. A fixed relative gap remains open. |
| Two levels on weighted cubic bipartite graphs | Equal strengths and two integer weights suffice for a fixed relative gap. |
| Structural entropy and logarithmic arrangement | The same strict hardness factors and an $O(\sqrt{\log n})$ approximation. A constant approximation for either would give one for the hierarchical map equation and conversely. |
| Depth | A constant loss can require $\Theta(\log\log n)$ levels, even on cubic bipartite graphs. Cycles require $\log^* n+O(1)$. |
| Prescribed connected parts on cubic graphs | Preserving an optimal size-constrained cut can cost $\Theta(\log n/\log\log n)$. Choosing the best extension among $(1+\varepsilon)$-optimal cuts costs $\Theta(1/\varepsilon)$ in the worst case. |

The [Challenge](Palomar/Challenge.lean) states the finite mathematical implications. The [Solution](Palomar/Solution.lean) proves them in the `MapEquation` namespace. The paper supplies the source hardness theorems, graph constructions, certificate construction and polynomial-time analyses. **Lean does not formalize end-to-end NP-hardness.**

| Declaration | Checked implication |
| --- | --- |
| `Hier.entropyIdentity`, `Hier.entropyFloor` | The entropy identity and an upper bound in terms of exits hold for regular graphs. Expansion gives a depth-independent lower bound. |
| `Hier.meanDepthBound` | For mean depth at most $h$, $S-\ln h\le L\le S+2(h-1)\ln2$. |
| `Hier.gridBounds`, `Hier.gridTest` | Given grid discrepancy, expansion and error bounds, encode a binary assignment, decode a tree and decide any promise with a strict cost margin. |
| `Hier.liftTest` | The published gap transfers under the projected-tree inequality, lifted witness comparison and overhead bound. |
| `blockGap`, `blockTest` | Under the prepared block hypotheses, any packing deficit $\delta$ costs at least $0.0003\delta$ nats above the benchmark. The test permits additive and relative error together. |
| `Walk.sweepCut` | A symmetric chain with a small low-conductance set has a small sweep set in the specified time window. |
| `Refinement.pureCode`, `Refinement.walkCertificate` | Capped labels yield a pure hierarchy. On regular graphs a supplied centroid certificate and removal history bound its cost against a reference code. |

## Proof outline

**Grid reduction.** An assignment satisfying a fraction $t$ of the equations yields a balanced partition of normalized cost at most $(7-t)/8$ up to arbitrarily small fixed error. Cutting a tree at two mass thresholds bounds the saving from deeper books. [Håstad’s gap](https://johanhastad.se/optimalinap.pdf) gives limiting costs $100/128$ and $101/128$. A block per vertex reduces the degree and adds a level to the witness. [The stronger estimate](docs/paper/sections/hardness.tex) above $1.01722078$ uses a separate [Max-Cut preprint](https://mathcommunity.github.io/oai-math-revised/papers/A-Direct-Proof-of-Optimal-Max-Cut-Hardness-September-23-2026/paper.pdf).

**Cubic flat reduction.** A canonical module contains the whole blocks of a three-vertex path. A tangent to the global exit term penalizes all other modules, including split blocks. The unweighted optimum on these instances is $\log_2\log_2 n+O(1)$ bits. This explains why a constant additive gap rules out an FPTAS while leaving the PTAS question open.

**Walk algorithm.** At each cap $k_i=2^{2^i}<n$, remove sets of size at most $4k_i^5$ using lazy walks. On irregular graphs, sample endpoint incidences and project by conditional expectations. Intersect each partition with all coarser ones. For the observed cut rates $c_i$, put $C=\sum_i2^ic_i$, $Z=\sum_i2^ic_i^2$ and $b=\mathbb E\ln\deg(Y)$. The [cost certificate](docs/paper/sections/walk.tex) gives

$$
\max\{\ln 2,b,Z/84672\}\le L_*\le L_{\rm out}\le 1+8\ln 2+12(\ln 2)C.
$$

## Verification

Lean and Mathlib are pinned to `v4.37.1`. See [verification](docs/verification.md) for prerequisites, independent numerical tests, the paper build and Palomar configuration.

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/check_sync.py
lake env lake comparator --config=Palomar/comparator.json
```

## Layout

[Library guide](docs/layout.md) · [Manuscript results](docs/results.md) · [Prior work](docs/prior-work.md) · [Palomar metadata](Palomar/formalization.yaml)

## Credits and license

[Credits](docs/CREDITS.md) · [Apache License 2.0](LICENSE)
