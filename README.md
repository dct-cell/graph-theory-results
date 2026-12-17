# Transversal numbers of longest paths and cycles

[Paper (PDF)](lpt-lct/lptlct.pdf) · [Lean 4 project](lpt-lct/lean/) · [Original question](lpt-lct/lean/LPTLCT.lean) · [Verification guide](lpt-lct/lean/README.md)

**The main theorems are fully formalized in Lean 4.**

How many vertices are needed to meet every longest path? Let $P(n)$ be
the largest answer among connected graphs on $n$ vertices. Define $C(n)$
analogously for longest cycles in two-connected graphs. For some
absolute $c>0$ and every sufficiently large $n$,

$$
c\log n\le\min\{P(n),C(n)\}\le\max\{P(n),C(n)\}\le n^{1/3}(\log n)^A.
$$

The proof gives $A=10^{14}$. This exponent is far from optimized.
The [statement in Lean](lpt-lct/lean/LPTLCT.lean) uses the least positive
integer that works for every graph of the corresponding order.

## Main results

- **High connectivity.** For every positive integer $r$ there are bipartite
  graphs of vertex connectivity exactly $r$ in which both transversal
  numbers grow at least logarithmically. For each $k\ge1$ and every sufficiently large order, one graph
  realizes the value $k+1$ for both families and their union. The construction allows either high minimum
  degree or logarithmic girth. This includes the case $r=4$.
- **One set for all choices of ends.** In a two-connected graph one set
  meets all paths longest between their own distinct ends, and all cycles
  longest through a specified edge. The ends and edge may vary.
- **Packing and covering.** For any family of such paths and cycles with
  at most $p$ pairwise vertex-disjoint members, the bound is
  $p(n/p)^{1/3}(\log(n/p))^A$ for large $n/p$. Connected bipartite
  examples require at least $c\,p\log(n/p)$ vertices even for the family
  of all longest cycles.
- **Matching between paths.** If a matching of $m\ge2$ edges joins two
  disjoint paths, some path between the ends of the first uses at least
  $m/(10^7\lceil\log_2 m\rceil^4)$ matching edges.

## Verification

With [elan](https://github.com/leanprover/elan) and Python 3 installed,
run the following from the repository root.

```sh
cd lpt-lct/lean
python3 verify.py --cache --all
```

The verifier builds from the pinned dependencies, checks the axiom set
and replays exported proofs with Lean's kernel. See the
[theorem index](lpt-lct/lean/README.md#guide-to-the-paper) for individual
statements and their proof files.
