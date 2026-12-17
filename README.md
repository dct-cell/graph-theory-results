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
$n$-vertex graph has a set of fewer than $n^{1/3+\varepsilon}$ vertices
meeting every longest path. In a two-connected graph the same set can
meet every longest cycle as well. More generally, the upper bound holds
for pairwise vertex-intersecting families of paths and cycles in which each
path is longest between its own ends and every cycle is longest in the graph.

The article and the Lean development prove the same main theorems. In the
proof of the exit lemma the article discards all affected blocks at once
and obtains short links by counting vertices. The formal proof handles
the two block sizes separately and groups disjoint links of least total
order by length. See the [proof guide and verification instructions](lpt-lct/lean/README.md).
