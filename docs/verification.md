# Verification

## Local checks

Use Linux with Elan, bubblewrap, Python 3.10 or later, NumPy, SciPy and PyYAML. The [toolchain](../lean-toolchain) and [manifest](../lake-manifest.json) pin Lean and Mathlib to `v4.37.1`. Run the commands at the repository root. For an independent rebuild, start with a clean checkout and the matching Mathlib cache.

| Command | Purpose |
| --- | --- |
| `lake exe cache get` | Fetch the Mathlib build cache for the pinned dependencies. |
| `lake build` | Compile the library and the Palomar modules. |
| `lake env lean scripts/Audit.lean` | Collect axiom dependencies of the library and Solution, including private declarations. |
| `python3 scripts/check_sync.py` | Compare the definition and theorem text, target list, module coverage, metadata, paper labels, citations and local links. |
| `bash scripts/check.sh` | Scan the proof sources for placeholders and run the independent checks. |
| `lake env lake comparator --config=Palomar/comparator.json` | Compare the exported terms, check the axiom policy and replay the solutions with Lean and NanoDa. |
| `bash scripts/paper.sh` | Run pdfLaTeX with cross-references and check the final log. The output is `.lake/paper/main.pdf`. |

The [Challenge](../Palomar/Challenge.lean) has intentional `sorry` bodies for the target statements. It imports Mathlib directly. The [Solution](../Palomar/Solution.lean) imports the proof library. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Comparator checks correspondence of Lean declarations. The [results index](results.md) and [verification section](paper/sections/verification.tex) describe the correspondence with the mathematics.

## Independent calculations

| Script | Comparison |
| --- | --- |
| [check.py](../scripts/checks/check.py) | Path packing before and after subdivision, block wiring and codebook costs. |
| [relative.py](../scripts/checks/relative.py) | Parity gadget, rational margins and sine bound, board statistics, incidence kernel and switches. |
| [hierarchy.py](../scripts/checks/hierarchy.py) | Direct entropy, exit expansion, structural path cost, depth bounds, trial probabilities, mass cuts, pruning and extremal ladder codes. |
| [centroid.py](../scripts/checks/centroid.py) | Pivot accounting against actual directed steps. |
| [degree_two.py](../scripts/checks/degree_two.py) | Dynamic programming against exhaustive enumeration on paths and cycles. |
| [walk.py](../scripts/checks/walk.py) | Integer walks, rational incidence projection, port rates, common refinements and numerical code costs. |
| [approximation.py](../scripts/checks/approximation.py) | Numerical HiGHS solutions followed by rational rounding and comparison with exact small separators. |

Finite examples can detect mistakes in a formula or implementation. The Lean proofs have no dependency on the numerical solvers or their outputs.

## Paper

The [source](paper/main.tex) uses `amsart`, Latin Modern, microtype, booktabs, geometry and hyperref. A TeX Live installation with the recommended and extra LaTeX packages, recommended fonts, Latin Modern and Poppler suffices. The [diagram source](figures/grid.svg) can be rendered with `rsvg-convert -f pdf docs/figures/grid.svg`. The paper uses the [vector PDF](paper/figures/grid.pdf). The [CI workflow](../.github/workflows/lean.yml) gives the build environment.

## Palomar

| Field | Value |
| --- | --- |
| Repository | [vltanh/lean4-map-equation-hardness](https://github.com/vltanh/lean4-map-equation-hardness) |
| Project root | `.` |
| Comparator configuration | [Palomar/comparator.json](../Palomar/comparator.json) |
| Metadata | [Palomar/formalization.yaml](../Palomar/formalization.yaml) |
| Challenge | `Palomar.Challenge` |
| Solution | `Palomar.Solution` |

The [manual preflight](../.github/workflows/palomar-preflight.yml) invokes the [pinned Palomar verifier](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8) in full mode for a publicly accessible commit. Local checks cover the proof terms and repository consistency. The hosted environment separately controls dependency resolution, independent kernel replay and rendering.
