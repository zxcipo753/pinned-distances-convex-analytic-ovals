# Average pinned distances in the rational plane

Peiwei Wu and Qian Peng · Version 1.1.1 · 3 December 2026

[English manuscript](paper.pdf) · [TeX source](paper.tex) · [Source and Lean proof bundle](rational-plane-source-and-lean.zip) · [Version 1.1.1 DOI](https://doi.org/10.5281/zenodo.24764922) · [First archived version](https://doi.org/10.5281/zenodo.24749631) · [Main Lean theorems](verification/RationalPinnedDistances.lean)

For any set of $n\ge 2$ rational planar points with no three collinear, let $D(p)$ count the distinct positive Euclidean distances from $p$ to the other points. We prove

$$\sum_p D(p)\ge n^2/2.$$

Some point therefore sees at least $\lceil n/2\rceil$ distinct distances. This gives the rational-coordinate case of [Erdős problem 982](https://www.erdosproblems.com/982) and implies [Fishburn's proposed lower bound](https://doi.org/10.1007/978-1-4614-7258-2_30) for convex polygons with rational vertices. Equality holds precisely for two points, the vertices of a rhombus, or two concentric squares with their diagonals at 45° to one another. The eight-point integer example attains equality at every pin. The case of arbitrary real vertices in the Erdős problem remains open.

The integer-lattice partition is credited to the 2019 [Divide Points problem](https://codeforces.com/problemset/problem/1270/E) and the parity argument in its [editorial discussion](https://codeforces.com/blog/entry/72611).

Hexagon submission identifier: `hexagon:2612.00264`.

## Rebuild the verification

From the directory containing this README, with elan installed, run

```sh
lake exe cache get
lake build
```

The package pins Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The [entry point](verification/RationalPinnedDistances.lean) proves the sum bound and its pinned consequence for the usual real Euclidean distance, derives the convex-polygon corollary from convex-hull extremality, and checks the octagon equality. The [Lean statement of Proposition 3](verification/RationalPropositionThree.lean) covers the power-of-two cardinality, recursive equality of the halves, cross-class multiplicities and perpendicular-bisector witnesses in the Euclidean metric. Section 3 of the paper proves the geometric classification of equality. The [build record](verification/build-check.txt) gives the axiom reports. Run `tectonic paper.tex` to rebuild the PDF.

## Author contributions and use of AI

Peiwei Wu and Qian Peng selected the rational-coordinate pinned-distance problem for investigation and directed the analysis of equality. Codex assisted with the literature search, the counting and geometric arguments, the Lean proofs, and drafting and revising the manuscript.

## License

[Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).
