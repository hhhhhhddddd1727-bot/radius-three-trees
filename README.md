# Induced radius-three trees with one hub per branch in triangle-free graphs

**Alex Chen**

For each $k \ge 3$ and $m \ge 2$, let $T(k,m)$ be formed by subdividing every edge of a $k$-leaf star once and attaching $m$ new leaves to each former leaf. The manuscript proves that triangle-free graphs with no induced copy of $T(k,m)$ have bounded chromatic number.

- [Manuscript PDF](radius-three-trees.pdf) contains the full written proof. The [LaTeX source](radius-three-trees.tex) is also available.
- [Lean source](RadiusThree.lean) formalizes the neighborhood-shattering obstruction, selected finite coloring and selection lemmas, and the packing argument under its stated coloring bounds.
- [Supplementary figures](figures/) illustrate graph configurations used in the argument.

## Build the manuscript

```sh
tectonic radius-three-trees.tex
```

## Check the Lean formalization

With Lean installed through Elan, run these commands from the repository root. The project uses Lean 4.19.0 and mathlib v4.19.0.

```sh
lake update
lake build
```
