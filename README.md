# Graph Theory Results

## LPT/LCT · Transversal numbers of longest paths and cycles

[Paper (PDF)](lpt-lct/lptlct.pdf) · [Lean 4 project](lpt-lct/lean/) · [Main theorems](lpt-lct/lean/LPTLCT/Upper/Quantitative/Main.lean) · [Lean entry point](lpt-lct/lean/LPTLCT.lean)

**Fully formalized in Lean 4.**

No constant number of vertices suffices to meet all longest paths, even
in bipartite graphs of any fixed positive vertex connectivity. For every
sufficiently large order $n$, the same examples have longest-path and
longest-cycle transversal numbers at least $c_r\log n$.
In particular, there are four-connected bipartite graphs in which
neither family has a common vertex.

There is an absolute constant $A$ such that, for all sufficiently large $n$,
every connected $n$-vertex graph has a set of fewer than $n^{1/3}(\log n)^A$ vertices
meeting every longest path. In a two-connected graph a single set works
for every pair of distinct ends and for every choice of an edge through
which a cycle must be longest.

Let $p$ be the maximum number of pairwise vertex-disjoint members of a
family of paths longest between their ends and cycles longest through
specified edges. For $n/p$ sufficiently large the transversal number is
less than $p(n/p)^{1/3}(\log(n/p))^A$. Connected bipartite examples require
at least $c\,p\log(n/p)$ vertices even for the family of all longest cycles.

The paper also proves two estimates for paths with prescribed ends.
For instance, if a matching of $m\ge2$ edges joins two disjoint paths,
a path between the ends of the first uses at least
$m/(10^7\lceil\log_2 m\rceil^4)$ matching edges.

The paper and Lean development use the same absolute logarithmic exponent
for the intersecting and packing bounds. In the
proof of the exit lemma the article discards all affected blocks at once
and obtains short links by counting vertices. The formal proof handles
the two block sizes separately and groups disjoint links of least total
order by length. See the [proof guide and verification instructions](lpt-lct/lean/README.md).
