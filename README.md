# Graph Theory Results

## LPT/LCT · Transversal numbers of longest paths and cycles

[Paper (PDF)](lpt-lct/lptlct.pdf) · [Lean 4 project](lpt-lct/lean/) · [Main theorems](lpt-lct/lean/LPTLCT.lean)

**Fully formalized in Lean 4.**

No constant number of vertices suffices to meet all longest paths, even
in bipartite graphs of any fixed positive vertex connectivity. For every
sufficiently large order $n$, the same examples have longest-path and
longest-cycle transversal numbers at least $c_r\log n$.
In particular, there are four-connected bipartite graphs in which
neither family has a common vertex.

For every $\varepsilon>0$ and all sufficiently large $n$, every connected
$n$-vertex graph has a set of at most $n^{7/18+\varepsilon}$ vertices
meeting every longest path. If the graph is two-connected, the set
can be chosen to meet every longest cycle as well.
