# Prior work

The scope is full expected description length for the stationary first-order walk on an undirected graph. Comparisons below distinguish vertex partitions from hierarchies, and existence of a cheap code from the performance of a search procedure. The [bibliography](paper/references.tex) gives the publication data.

## Map equation and community detection

[Rosvall and Bergstrom (2008)](https://doi.org/10.1073/pnas.0706851105) use flow to compress walks with a partition. [Rosvall, Axelsson and Bergstrom (2009)](https://arxiv.org/abs/0906.1405) develop the two-level code. Equations (2) to (4) of [Rosvall and Bergstrom (2011)](https://doi.org/10.1371/journal.pone.0018209) give the multilevel recursion. [Kawamoto and Rosvall (2015)](https://doi.org/10.1103/PhysRevE.91.012809) analyze resolution limits using expanded codelengths. The [shared-book identity](paper/sections/books.tex) writes the rate at each book as twice its exit flow plus the probability of a lowest shared book there. It accounts for direct vertices even when a book also names submodules.

| Source | What the cited passage establishes |
| --- | --- |
| [Brandes et al., *On Modularity Clustering*](https://publikationen.bibliothek.kit.edu/en/1000015071) | A complexity result for modularity. The map cost has a global entropy term in the total exit flow and different local charges. |
| [Hamann, *Scalable Community Detection*, §1.3.4](https://publikationen.bibliothek.kit.edu/1000133317/116133619) | Reports a lack of a known complexity result for map equation optimization at the time of the thesis. |
| [Smiljanić et al., tutorial, §4](https://arxiv.org/abs/2311.04036v3) ([journal version](https://doi.org/10.1145/3779648)) | Discusses the search problem in the wider context of community detection. The passage gives no objective-specific reduction. |
| [von Pichowski, Blöcker and Scholtes, *MDL-Pool*, §2](https://arxiv.org/abs/2409.10263v2) | Calls the optimization NP-hard. The passage does not derive a gap for the ordinary objective. |
| [Smith et al., *Partitioning Networks with Node Attributes by Compressing Information Flow*, §4](https://scholar.cgu.edu/allon-percus/wp-content/uploads/sites/11/2017/02/cme.pdf) | Suggests a traveling-salesman reduction for the Content Map Equation. An argument using attributes would need to establish the restriction to ordinary unweighted inputs. |

The [grid proof](paper/sections/gap.tex) gives a balanced low-cost witness and a lower bound for every hierarchy. The [path-packing proof](paper/sections/flat.tex) treats cubic graphs with flat codes on both sides. The latter distinction matters because reducing the degree in the grid proof consumes a level.

## Structural entropy and hierarchical clustering

[Li and Pan (2016)](https://doi.org/10.1109/TIT.2016.2555904) define structural entropy using coding trees. [Pan, Fan, Long and Zheng (UAI 2025)](https://proceedings.mlr.press/v286/pan25a.html), Proposition 1 and Theorems 1 and 2, relate this objective to log volume and analyze cardinality-based clustering on expanders and spectrally clustered graphs. Their conclusion raises NP-hardness and worst-case approximation for the volume cost. [Su, Peng, Pan and Li (online December 2026)](https://doi.org/10.53941/tgina.2027.100007), $9.2 and 9.5, discuss fixed-depth optimization and the relation to the map equation.

For a uniform directed edge $(X,Y)$, let $J$ be its common ancestor. On simple unweighted graphs, in natural units,

$$
\frac{1}{|E|}\sum_{xy\in E}\ln\operatorname{vol}(J_{xy})
= S+\mathbb E\ln\deg(Y).
$$

The nonnegative shift means that an approximation ratio for $S$ transfers to the log-volume sum. Subtracting it need not preserve a ratio. On the fixed-degree hard families the shift is constant and the optimum grows logarithmically. [Corollary 10.1](paper/sections/hardness.tex) therefore transfers every strict gap. The low-cost structural trees have depth two at sufficiently large fixed degree and depth three in the cubic construction. Resolving all nodes into binary splits can only decrease $S$, but may increase depth and map cost. The [mean-depth inequalities](paper/sections/comparison.tex) concern one fixed tree. [Pruning](paper/sections/pruning.tex) and [centroid decomposition](paper/sections/centroid.tex) compare the reoptimized costs.

For a cardinality cost, [Charikar and Chatziafratis (SODA 2017)](https://arxiv.org/abs/1609.09548), Theorems 2.6 and 4.5 and Remark 1, give bounds that depend on how the transform grows. For $f(x)=\ln(1+x)$ the drop from $n$ to a fixed fraction of $n$ is bounded, so $c_f$ grows as $\Theta(\log n)$. The linear-cost guarantee alone gives no such guarantee for this logarithmic transform. [Roy and Pokutta (JMLR 2017)](https://www.jmlr.org/papers/volume18/17-081/17-081.pdf), Corollary 28, obtain $O(c_n+\log n)$ with $c_n$ the maximum increment. Their §7 hardness result uses linear cost. The [walk algorithm](paper/sections/walk.tex) charges log volume and the intermediate books of the map code.

## Logarithmic arrangement

[Chierichetti et al. (KDD 2009)](https://doi.org/10.1145/1557019.1557049), Theorem 3, treat hardness on multigraphs. [Mestre and Pupyrev (ISAAC 2022)](https://doi.org/10.4230/LIPIcs.ISAAC.2022.7) give an $O(\log(k+1))$ approximation for treewidth $k$ and discuss the complexity on simple graphs and sublogarithmic approximation. Their bit cost for a positive edge span $a$ is $1+\lfloor\log_2 a\rfloor$. The real cost $1+\log_2 a$ is larger by less than one. Both are at least one. Hence constant and square-root logarithmic bounds transfer between conventions. The additive loss vanishes relative to the diverging optimum on the [regular hard families](paper/sections/projection.tex).

[Dhulipala et al. (KDD 2016)](https://arxiv.org/abs/1602.08820), Theorem 1, concern successive gaps between positions in an ordered neighbor list. Such a gap may skip the position of the vertex whose list is encoded. An edge-span reduction must account for that difference.

## Separators and walks

[Lee (SODA 2017)](https://arxiv.org/abs/1607.05122), Theorem 1.4, gives an $O(\log k)$ guarantee for cutting edges to bound component size by $k$. The [metric rounding argument](paper/sections/flat-algorithm.tex) permits size $2k$ and tracks the dependence on the reference cut. [Oveis Gharan and Trevisan](https://arxiv.org/abs/1204.2021), Theorem 1.2, and [Kwok and Lau](https://arxiv.org/abs/1204.4666), Theorem 1.1, provide the small-set expansion methods behind the sweep. A guarantee for one small set leaves the cost of subsequent removals and the nesting across scales to be proved.

In the [residual walk proof](paper/sections/walk.tex), missing transitions become self-loops. Summing the removal charges gives a cut rate at most $28\sqrt p$ from reference rate $p$. Centroid volumes bound the sum of squared rates over scales. The common refinement then charges all the intermediate books. On irregular inputs a walk on incidences permits deterministic projection by conditional expectations. The [prescribed-cut examples](paper/sections/cuts-prescribed.tex) quantify the loss when chosen parts must remain intact.

## Sources of hardness

* [Håstad (JACM 2001)](https://johanhastad.se/optimalinap.pdf), Theorems 5.4 and 5.14, supply the ternary parity gap and Sorkin gadget. A satisfied row earns 12 and a failed row earns 10 out of 16. This gives limiting binary scores $3/4$ and $11/16$. Their images under $(7-t)/8$ are $100/128$ and $101/128$. The [finite test](../MapEquation/GapTransfer.lean) allows an explicit strict margin.
* [Monnot and Toulouse, HAL version](https://hal.science/hal-00152314/document), Theorem 3.5 at $k=3$, supply the disjoint-path packing promise for bipartite graphs of maximum degree three. [Subdivision](paper/sections/packing.tex) and [block stability](paper/sections/stability.tex) propagate its uncovered fraction to a cost gap.
* [*A Direct Proof of Optimal Max-Cut Hardness*, October 30, 2026](https://mathcommunity.github.io/oai-math-revised/papers/A-Direct-Proof-of-Optimal-Max-Cut-Hardness-September-23-2026/paper.pdf), Theorem 1.2, is a separate preprint input. Its rational edge distribution and tunable $t$ give the limiting ratio $(13-2\arcsin(t)/\pi)/(13-t)$. At $t=39/50$ the [rational calculation](../scripts/checks/relative.py) certifies a value above $1.01722078$. The published $101/100$ route is independent of this input.
* [Etessami, Stewart and Yannakakis](https://arxiv.org/abs/1304.5429) give the fixed-number-of-bases comparison used for arbitrary binary rational thresholds. [Clearing the symbol denominators](paper/sections/decision.tex) bounds the bit length of the bases for polynomial total integer weight.

## Related formalizations and search scope

The [independent formalization of Rosvall, Axelsson and Bergstrom](https://github.com/formal-network-science/lean4-rosvall2009/tree/4f4c9847f6e8fa4b4ca68892fda4ab1576fa8fdf) includes `equation4`, `equation5`, `entropyRate_le_codelength` and `levels_stop`. Those results concern flat formulas, a coding inequality and termination of heuristic search. The [comparison targets](../Palomar/Challenge.lean) here use separate definitions. The [Lean Max-Cut account](https://github.com/openai/math/blob/main/lean/docs/102.md) concerns the unweighted ratio. The numerical specialization above uses the weighted promise stated in the preprint.

The search through December 25, 2026 covered journal and conference articles, arXiv, theses, citation trails, public Lean repositories and the Palomar registry. Search terms combined map equation, Infomap, two-level and hierarchical coding, structural entropy, log-volume clustering, logarithmic arrangement, bounded components and small-set expansion with hardness, approximation, complexity and formalization. These comparisons concern the cited statements and do not establish publication priority.
