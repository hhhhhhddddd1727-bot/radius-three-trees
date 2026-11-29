# Research summary

Alex Chen’s paper studies an eleven-vertex tree in triangle-free graphs. The tree consists of a central vertex joined to two branching vertices. Each of those two vertices has two length-two arms. It is a proper induced subtree of the fifteen-vertex complete binary tree of height three. The figure on the first page shows the two side by side.

The Gyárfás–Sumner conjecture predicts that avoiding any fixed induced tree bounds the number of colors needed for graphs with a fixed clique bound. For these triangle-free hosts, the question is whether forbidding the eleven-vertex tree guarantees a constant number of colors, however large the graph is.

## What the paper proves

Take any family of mutually separated complete bipartite subgraphs of a fixed size. Call them *cores*. Separation means that distinct cores are at distance at least three. A vertex at distance two reaches a core when it can arrive there in two edges, through a vertex called a *port*.

- **Bounded reach gives a constant.** If each vertex in the part under consideration reaches at most b cores, that part has a chromatic bound linear in b for fixed core size. This holds for arbitrary separated families, with arbitrary port degrees. The proof treats vertices reaching exactly one or two cores, then uses a five-list covering lemma to reduce bounded lists to those cases.
- **The whole graph has a log-squared bound.** An n-vertex triangle-free graph avoiding the eleven-vertex tree admits an ordinary proper coloring with a number of colors bounded by a constant times the square of one plus the natural logarithm of n. Random thinning of the cores repeatedly exposes vertices that reach exactly one retained core.
- **There are local results for the larger tree.** In triangle-free graphs avoiding the fifteen-vertex binary tree, the paper bounds the union of closed neighborhoods of separated cores by a constant. For a radius-two ball it obtains a log-squared bound in the order of the ambient graph. A separate constant bound for radius-two hosts avoiding the eleven-vertex tree was already known from Martin, and the manuscript gives another proof suited to the core argument. [Martin](https://arxiv.org/pdf/1605.06638v2)

The log-squared exponent improves the exponent 28 obtained by applying the cited general polylogarithmic theorem to triangle-free graphs and this particular tree. The novelty audit records which nearby results apply and which comparisons are still uncertain. [Bierbaumer–Bučić, version 1](https://arxiv.org/html/2611.06699v1), [Novelty audit](NOVELTY_AUDIT.md)

## What remains open in the paper

In a maximal family of separated cores, the outer vertices with no nearby core have bounded chromatic number by an existing theorem. The unresolved part is the distance-two layer when the number of reachable cores per vertex is unbounded. The proof controls this layer with a bound that grows with graph order. It leaves the global constant-color question for both trees unresolved.
