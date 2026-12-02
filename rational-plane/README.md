# Average pinned distances in the rational plane

Peiwei Wu and Qian Peng. [English manuscript](paper.pdf) · [Archival DOI](https://doi.org/10.5281/zenodo.24749631) · [Main Lean theorems](verification/RationalPinnedDistances.lean)

For any set of $n\ge 2$ rational planar points with no three collinear, let $D(p)$ count the distinct positive Euclidean distances from $p$ to the other points. We prove

$$\sum_p D(p)\ge n^2/2.$$

Some point therefore sees at least $\lceil n/2\rceil$ distinct distances. This gives the rational-coordinate case of [Erdős problem 982](https://www.erdosproblems.com/982) and implies [Fishburn's proposed lower bound](https://doi.org/10.1007/978-1-4614-7258-2_30) for convex polygons with rational vertices. An integer octagon has four distances at every pin and attains equality. The case of arbitrary real vertices in the Erdős problem remains open.

## Rebuild the verification

From the directory containing this README, with elan installed, run

```sh
lake exe cache get
lake build
```

The package pins Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The [entry point](verification/RationalPinnedDistances.lean) proves the sum bound and its pinned consequence for the usual real Euclidean distance, derives the convex-polygon corollary from convex-hull extremality, and checks the octagon equality. The [build record](verification/check.txt) gives the kernel axiom reports. Run `tectonic paper.tex` to rebuild the PDF.

## Author contributions and use of AI

Peiwei Wu and Qian Peng selected the rational-coordinate case of the pinned-distance problem for investigation. Codex carried out the literature search, derived the parity and counting argument, formalized it in Lean, and drafted and revised the manuscript.

## License

[Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).
