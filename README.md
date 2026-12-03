# Pinned distances on convex analytic ovals

Peiwei Wu and Qian Peng · Version 1.1.0 · 3 December 2026

[Version 1.1.0 DOI](https://doi.org/10.5281/zenodo.24762571) · [First archived version](https://doi.org/10.5281/zenodo.24747778) · [Read the paper](paper.pdf) · [TeX source](paper.tex) · [Source and Lean proof bundle](analytic-ovals-source-and-lean.zip) · [Erdős problem 982](https://www.erdosproblems.com/982)

For any set of $n$ points on a fixed noncircular, strictly convex, real-analytic closed plane curve $\Gamma$, some point determines at least $n-1-O_\Gamma(n^{5/6})$ distinct positive distances to the other points. For algebraic ovals of degree at most $d$ the loss improves to $O_d(n^{5/7})$. The proof relates isosceles triples to a local midpoint identity that forces constant curvature.

The smooth construction gives a different outcome. For each $1/2<c<1$ there is one smooth oval of positive curvature with no circular arc that contains arbitrarily large samples in which every point determines at most $c n$ distances. The bounds for analytic ovals depend on the supporting curve or its degree. The sharp half bound for arbitrary convex polygons remains open.

Hexagon submission identifier: `hexagon:2612.00258`.

## Companion paper on rational coordinates

[Average pinned distances in the rational plane](rational-plane/) proves that any set of $n \ge 2$ rational planar points with no three collinear has total pinned-distance count at least $n^2/2$. The equality cases are pairs of points, rhombi and eight-point configurations formed by two concentric squares at a relative angle of 45°. The companion paper proves the classification geometrically and provides a Lean proof of the average bound and the recursive equality conditions.

## Verification

The paper gives the geometric and incidence arguments in writing. Lean 4.33.1 verifies six supporting lemmas. [ChordJets.lean](verification/ChordJets.lean) checks the finite jet identities and consequences of constant speed used in the curvature argument. [ShellCounts.lean](verification/ShellCounts.lean) counts ordered equal-distance pairs, bounds lost distances and extracts a pin by averaging. The analytic continuation, curve classification and published incidence theorems used for the main result are outside the Lean development.

With elan and Git installed, run in the repository root:

```sh
lake exe cache get
lake build
```

The [build report](verification/build-check.txt) and the accompanying check records list the axioms of all six statements and the source checksums. To rebuild the manuscript, run `tectonic paper.tex`.

## Author contributions and use of AI

Peiwei Wu and Qian Peng selected Erdős's pinned-distance problem for investigation and directed the mathematical analysis and revisions. Codex assisted with the literature search, the bisector and curvature arguments, the Lean formalization of the six supporting lemmas, and the drafting and revision of the manuscript.

## Reuse

This version is available under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).
