# Results and proof scope

[Manuscript](paper/main.pdf) · [Formal statements](../Palomar/Challenge.lean) · [Proofs](../Palomar/Solution.lean) · [Module guide](layout.md)

The first column links to the manuscript source. The final column describes the Lean argument or identifies the paper proof. Names in the comparison interface are relative to `MapEquation`. Costs use natural logarithms except for bit thresholds. The results concern full expected lengths per stationary step.

The computational claims use the [source promises](prior-work.md) and the constructions in the paper. The Lean tests quantify over returned codes satisfying an approximation inequality. They do not assume that a polynomial-time approximation algorithm exists.

## Main questions

| Paper | Conclusion | Scope |
| --- | --- | --- |
| [1.1](paper/sections/introduction.tex) | Hierarchies are exactly optimizable at maximum degree two. At every fixed regular degree at least three, each factor below $101/100$ is NP-hard against depth-three witnesses. | `Hier.liftTest` checks the finite test. The [interval algorithm](paper/sections/degree-two.tex), construction and complexity are paper proofs. |
| [1.2](paper/sections/introduction.tex) | Two-level hardness with unrestricted output at large fixed degree. Cubic two-level hardness depends on weights. | `Hier.gridTest` and `blockTest` use different source promises. |
| [1.3](paper/sections/introduction.tex) | A pure code of depth at most $1+\lceil\log_2\log_2 n\rceil$ has cost at most $7+3500\sqrt{L_*\log_2 n}$. | `Refinement.walkCertificate` for supplied data on regular graphs. The paper constructs the runs and extends the algorithm to irregular graphs. |
| [1.4](paper/sections/introduction.tex) | Constant approximation is equivalent for hierarchical map cost, its connected cubic bipartite restriction with any fixed girth floor, structural entropy and logarithmic arrangement. | Conversions in [Layout](paper/sections/layout.tex). The library supplies projection and trace estimates. |

## Entropy at a fixed tree

| Paper | Conclusion | Scope |
| --- | --- | --- |
| [2.1](paper/sections/books.tex) | Book use is $2e_v+d_v$. Summing weighted entropies gives the full map cost. | `Hier.entropyIdentity` for simple regular graphs, with arbitrary mixed books. |
| [3.1](paper/sections/comparison.tex) | $S+\ln\gamma-1\le L$ under expansion. Always $L\le S+(\ln2)(1+2\sum e_v)$. | `Hier.entropyFloor` and `Hier.entropyIdentity`. [Trial](../MapEquation/Trial.lean) sums the sharper nonroot usage bound. |
| [3.2](paper/sections/comparison.tex) | At mean depth $\bar h$, $-\ln\bar h\le L-S\le2(\bar h-1)\ln2$. At maximum depth $h$, the exact suprema of $L-S$ and $S-L$ are $2(h-1)\ln2$ and $b_h$, respectively. | `Hier.meanDepthBound` on regular graphs. The recurrence $b_1=0$, $b_{j+1}=b_j+e^{-1-b_j}$, asymptotic $\ln h-1+o(1)$ and circular ladders are paper proofs. |

## Grid reduction and degree

| Paper | Conclusion | Scope |
| --- | --- | --- |
| [4.1](paper/sections/gap.tex) | A balanced flat witness costs at most $(100/128+\varepsilon)\ln N$. Every NO hierarchy costs at least $(101/128-\varepsilon)\ln N$. | `Hier.gridTest` and `GridInstance.distinguish` require expansion, discrepancy, finite error budgets and the source promise. |
| [4.2](paper/sections/gap.tex) | Normalized optimum is within $\eta$ of $(7-\kappa)/8$ for maximum binary score $\kappa$. | `Hier.gridBounds` gives map encoding and one decoded assignment for both lower bounds. Polynomial construction and structural encoding use the paper. |
| [5.1](paper/sections/cuts.tex) | Coarse and fine cuts bound the log mass of the shared book. | [MassCuts](../MapEquation/MassCuts.lean) constructs the partitions and proves the finite estimate. |
| [6.1](paper/sections/grid.tex) | A single unweighted regular graph approximates ideal collisions uniformly over partitions. | [Graph construction](paper/sections/graph.tex) in the paper. The discrepancy is an input to `GridInstance`. |
| [6.2](paper/sections/grid.tex) | Small classes bound ideal agreement by $QMa$ and by $(1+t)/4+2\sqrt{Ma}$ for a decoded score $t$. | [Collision](../MapEquation/Collision.lean), [Profiles](../MapEquation/Profiles.lean) and [Rounding](../MapEquation/Rounding.lean) supply finite inequalities and rounding. |
| [7.1](paper/sections/graph.tex) | Switching removes short cycles under the prescribed sparsity and distance bounds. | Construction and running time in the paper. Small switches are exercised by [relative.py](../scripts/checks/relative.py). |
| [8.1](paper/sections/decoding.tex) | Flat label agreement is at most $(1+t)\ln Q/4+\ln M+5$ in the ideal test. | [Grid](../MapEquation/Grid.lean) and [Relative](../MapEquation/Relative.lean) give the weighted estimates under discrepancy. The integrated hierarchical decoder in the same section uses a paper proof. |
| [9.1](paper/sections/projection.tex) | Representatives project all size thresholds at once. Internal crossings pay for displaced ports. | [Ports](../MapEquation/Ports.lean) proves the representative and threshold accounting. Restriction of a tree is a paper argument. |
| [9.2](paper/sections/projection.tex) | Bipartite regular blocks have separated ports and expansion after edge removal. | Expander existence, degree choices, construction and matching are paper proofs. |
| [10.1](paper/sections/hardness.tex) | Hardness at depth caps at least two at large fixed degree and at least three in degree three, for structural entropy and log volume. | Paper corollary. The volume objective divided by edge count is $S+\mathbb E\ln\deg(Y)$ in nats. |
| [10.2](paper/sections/hardness.tex) | The hierarchical threshold problem is strongly NP-complete even with integer bit thresholds. | The paper bounds certificate sizes and compares products of powers. |
| [10.3](paper/sections/hardness.tex) | The cost gap holds with a prescribed number of equal modules. Maximizing savings is hard above $27/28$ of optimum. | Paper consequences of the gap. For symmetric multiplicative value estimates the cost obstruction is the square root of the limiting ratio. |

## Flat codes on cubic graphs

| Paper | Conclusion | Scope |
| --- | --- | --- |
| [11.1](paper/sections/flat.tex) | A constant additive gap persists at girth at least $\tfrac12\log_2\log_2 N-O(1)$ on unweighted cubic bipartite graphs. | [Hardness](../MapEquation/Hardness.lean) proves `unweighted` for supplied wiring, geometry and calibration. The packing hardness and realization are external to the test. |
| [11.2](paper/sections/flat.tex) | Weights $1$ and $O(\log N)$ give a fixed relative gap with equal strengths. A fixed rational threshold suffices on a subfamily. | `two_weight` and `relative_gap` in [Hardness](../MapEquation/Hardness.lean) assume prepared data. Threshold limits are paper proofs. |
| [12.1](paper/sections/packing.tex) | Subdividing an edge by three vertices increases the maximum path packing by one. | [Subdivision](../MapEquation/Subdivision.lean) proves the local equivalence `plus_one` with the unaffected part fixed. |
| [13.1](paper/sections/stability.tex) | If noncanonical modules carry a fraction $\alpha$ of the mass, the partition costs at least $T+0.0003\alpha$ nats. Equality at $T$ characterizes canonical partitions. | The per-partition estimate follows from [`stability` and `normalize`](../MapEquation/Objective.lean) with [`Blocks.certify`](../MapEquation/Reduction.lean) in the proof library. Under `Tune` and `Blocks`, `blockGap` characterizes partitions of cost at most $T$. Its lower bound $T+0.0003\delta$ requires `PackingBound G δ`, meaning every disjoint path packing leaves at least a fraction $\delta$ of the atoms uncovered. |
| [14.1](paper/sections/blocks.tex) | Small split modules in the unweighted construction admit whole-block repair with a boundary penalty. | [Rows](../MapEquation/Rows.lean), [Cycles](../MapEquation/Cycles.lean) and [Cubic](../MapEquation/Cubic.lean) use the incidence and geometry conditions. |
| [15.1](paper/sections/decision.tex) | Binary rational thresholds are in NP for polynomially bounded total integer weight. | Paper proof using fixed-base-count power comparisons. `blockTest` is the separate finite decision implication. |
| [16.1](paper/sections/variants.tex) | Connected unweighted cubic graphs have flat cost at least $\ln\ln N-O(1)$ nats. The hard family attains that order up to an additive constant. | Paper proof. This gives hardness at $1+c/\log_2\log_2 N$ and precludes an FPTAS unless P equals NP. |
| [16.2](paper/sections/variants.tex) | The cubic additive gap persists for each fixed rational recorded uniform jump rate in $(0,1)$. | The perturbed charge and uniform limiting estimates are paper proofs. |

## Conversions and approximation

| Paper | Conclusion | Scope |
| --- | --- | --- |
| [18.1](paper/sections/pruning.tex) | Random height pruning gives $L\le S+2\sqrt{(\ln2)S}+\ln2$. Purity costs at most $2\ln2$ extra. | Pruning in the paper. [hierarchy.py](../scripts/checks/hierarchy.py) integrates over offsets on small trees. |
| [19.1](paper/sections/centroid.tex) | A step visiting a book of count $w$ costs at least $\ln(w/d_Y)$. | [Transport](../MapEquation/Transport.lean) proves the suffix estimate for a supplied trace. |
| [19.2](paper/sections/centroid.tex) | Centroid splitting gives $S\le L+2\ln(8L+34)$ and $S\le2L+16$. The ratio of optima tends to one if either diverges. | [Transport](../MapEquation/Transport.lean) proves the finite bounds from pivot data. The paper constructs the tree and combines with pruning. |
| [20.1](paper/sections/flat-algorithm.tex) | Size cap $2k$ and crossing rate at most $4(1+\ln(4k))p_k$ by deterministic metric rounding. | [MetricRounding](../MapEquation/MetricRounding.lean) checks radius averaging and center choice under the counting identities. The LP algorithm is in the paper. |
| [20.2](paper/sections/flat-algorithm.tex) | Size at most $u$ and crossing rate $p$ imply flat cost at most $\ln u+p\ln D+4$. | [EntropyBounds](../MapEquation/EntropyBounds.lean) uses symbol and class counts. |
| [20.3](paper/sections/flat-algorithm.tex) | The flat output costs at most $1414(H_0/m)L_*$, a factor $O(\log n/\log\log n)$ against any hierarchy. | [Candidates](../MapEquation/Candidates.lean) proves `flat_sublog` under centroid and rounding hypotheses. |
| [21.1](paper/sections/layout.tex) | An order of real log-span cost $A$ yields a code of cost $O(A)$ on any simple graph. | The paper weighs dyadic intervals by degree and enumerates shifts. |
| [22.1](paper/sections/walk.tex) | A small reference set of conductance $\phi$ gives a sweep of size at most $4k^5$ and conductance at most $7\sqrt\phi$. | `Walk.sweepCut` for symmetric chains given a dyadic horizon. [Peeling](../MapEquation/Peeling.lean) treats the time window and the residual accounting. |
| [22.2](paper/sections/walk.tex) | At minimum degree at least three and girth $g\ge4$, $L_*\ge g/2592$. The approximation factor is $O(\sqrt{(\log n)/g})$. | `girth_floor` in [Synthesis](../MapEquation/Synthesis.lean) uses a tail bound obtained in the paper from the irregular Moore bound. |
| [22.3](paper/sections/walk.tex) | If successive blocks meet the internal cut condition, $q_{i+1}^2\le784\max(1,2B)p_{k_i}q_i$. Bounded $B$ gives a constant factor. | [WalkProgress](../MapEquation/WalkProgress.lean) and `port_code` use rate inequalities. Incidence resampling and conditional expectations are paper arguments. |

## Limits on the hierarchy

| Paper | Conclusion | Scope |
| --- | --- | --- |
| [23.1](paper/sections/cuts-prescribed.tex) | Preserving a prescribed optimum with connected parts costs at most $O(\min\{k,\log n/\log k\})$ on cubic graphs. A unique optimum can force loss $\Theta(\log n/\log\log n)$. | [Greedy](../MapEquation/Greedy.lean) proves rigidity and extension estimates for given counts. The graph and the spectral argument are in the paper. |
| [23.2](paper/sections/cuts-prescribed.tex) | Optimizing the extension over cuts within $1+\varepsilon$ gives worst-case loss $\Theta(1/\varepsilon)$ as $\varepsilon$ decreases to zero. | [Greedy](../MapEquation/Greedy.lean) checks deficit and intersection estimates. The paper uses a reference optimum, so the result is existential. |
| [24.1](paper/sections/depth.tex) | With $a_0=n$ and $a_{i+1}=1+\ln a_i$, cycle cost lies between $a_h-1$ and $a_h+12$. Constant loss requires $\log^*n+O(1)$ levels. | [Depth](../MapEquation/Depth.lean) proves the arity potential and upper induction step. The paper constructs interval books. |
| [24.2](paper/sections/depth.tex) | Every code admits a pure conversion of depth $O(1+\log\log n)$ at constant loss. Matching necessity holds even for cubic bipartite graphs. | [Depth](../MapEquation/Depth.lean) and [CubeProfile](../MapEquation/CubeProfile.lean) check the path and entropy inequalities. The fiber graphs and asymptotic transfer are paper proofs. |

## Further consequences and assumptions

* **Error budgets.** The [grid decoder](paper/sections/decoding.tex) sends limiting YES and NO scores $y>z$ to a strict threshold $(7-z)/(7-y)$. The published source yields $101/100$. The [weighted Max-Cut promise](prior-work.md#sources-of-hardness) gives the separate estimate above $1.01722078$. Neither source theorem is a Lean axiom. The data passed to the tests include the promise disjunction.
* **Expansion and girth.** The [degree lift](paper/sections/hardness.tex) adds $\ln k+f(1+\alpha)-f(\alpha)$ to the old witness cost scaled by the external edge fraction $\alpha$. The projection, positive expansion and strict overhead inequality in `Hier.liftTest` apply to the returned tree. The logarithmic separation rules out $o(\log n)$ additive error on those families unless P equals NP.
* **Structural trees and arrangements.** Binary refinement decreases or preserves structural cost without a depth guarantee. [Dyadic shifts](paper/sections/projection.tex) give $A\le1+T$ and $T\le A+2$ in the respective conversions between real log span and log ancestor size. The integer span cost is within one bit per edge. On fixed-degree graphs the volume shift is constant.
* **Teleportation.** For a fixed rational $0\le\tau<1$, the [grid calculation](paper/sections/hardness.tex) gives the strict factor $(101+27\tau)/(100+28\tau)$ for recorded uniform jumps. The cubic flat result uses a separate perturbed tangent. Both use the cost of *recorded* jumps.
* **Flat cost test.** Write $B$ for block size. The [decision margin](paper/sections/decision.tex) is $u(\ln B+3.2654)+b<0.0003\delta$ for relative excess $u$ and additive error $b$ in nats. `Tune` fixes a scale and tangent slope. In `Atoms`, `strong` and `weak` are abstract set functions subject to local upper bounds. On triples `S` with `strong S = 2`, `weak S` must vanish. Elsewhere it may be negative. The manuscript's [graph construction](paper/sections/packing.tex) realizes these functions as induced edge counts. `Blocks` requires the supplied cut function to satisfy validity bounds, the whole-block boundary formula and a repair inequality for small split modules.
* **Small-degree optimization.** Components combine by degree mass. On paths and cycles the [dynamic program](paper/sections/degree-two.tex) optimizes book arities and endpoint counts using exact products. [degree_two.py](../scripts/checks/degree_two.py) tests mixed and pure variants.
* **Separator profile.** For $k_i=2^{2^i}<n$, write $p_{k_i}$ for the minimum edge fraction cut at cap $k_i$. The [profile](paper/sections/layout.tex) $1+\sum_i2^i p_{k_i}$ is within constant factors of the optimum. Efficient strongly sublinear balanced separators suffice for a constant approximation, in particular on fixed-minor-free classes. Substituting the [metric LP](paper/sections/flat-algorithm.tex) gives order $\log\log n$ on fixed-degree expanders with optimum of order $\log n$.
* **Walk certificate.** In `Transport.Certificate`, costs and volumes are numerical witnesses. Each step `e` admits a `Trace` from `w (pivot e)` to `degree e` of cost at most `cost e`. The load at pivot `v` is at most `w v`. At each scale $j$, the volumes `s v` with `k v = j` sum to at most `Grid.size E`. The mean cost is at least $\ln 2$ and at least the mean log degree. `Refinement.walkCertificate` requires each `degree e` to equal the regular graph's degree and the mean cost to equal the reference tree's codebook entropy. Individual costs may differ from the corresponding code lengths. The manuscript's [centroid construction](paper/sections/centroid.tex) uses actual code paths and pieces with disjoint leaf sets at each scale.
* **Walk history.** At scale $i$, let $p$ be the fraction of steps `e` with `Transport.radius R e` above $2^i$. For residual fraction $r$, `Refinement.History` requires the supplied reference parts to have size-weighted mean conductance at most $p/r$. The run's charges sum to the observed crossing rate. Each label class must have the size of some set chosen in that run. The manuscript's [peeling construction](paper/sections/walk.tex) takes the reference parts from the comparison code's centroid tree and uses the removed sets as label classes. [Refinement](../MapEquation/Refinement.lean) constructs the pure tree from the labels. [Synthesis](../MapEquation/Synthesis.lean) proves the square-root bound and obtains a constant factor under an additional linear progress inequality.

## Open questions

[Prior work](prior-work.md) distinguishes the flat cubic problem from unrestricted optimization. A fixed relative gap or a PTAS for the former, a constant approximation or a growing hardness factor for the latter, and a sharp additive comparison of the *optima* would each settle a different question. The fixed-tree extrema leave the last question open because the two objectives may choose different trees.
