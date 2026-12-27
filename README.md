# Graph theory results

Two projects with proofs in Lean 4.

## Counterexamples to the Erdős–Hajnal conjecture

[Lean 4 project](erdos-hajnal/lean/)

The conjecture ([Erdős problem 61](https://www.erdosproblems.com/61)) says
that for every graph $H$ there is $\varepsilon>0$ such that every $n$-vertex
graph with no induced $H$ has a clique or an independent set of size at least
$n^\varepsilon$. It is false.

**Theorem.** For every sufficiently large $n$ there is an $n$-vertex graph
whose cliques and independent sets all have fewer than
$\exp((\log n)^{99/100})$ vertices, and which has no induced copy of any graph
on which three tokens can be rotated.

This applies to every cycle of length at least seven and to almost all trees.

## Transversal numbers of longest paths and cycles

[Paper (PDF)](lpt-lct/lptlct.pdf) · [Lean 4 project](lpt-lct/lean/)

Let $P(n)$ be the largest number of vertices needed to meet every longest
path in a connected graph on $n$ vertices. Define $C(n)$ in the same way for
longest cycles in two-connected graphs.

**Theorem.** There are absolute constants $c,A>0$ such that for every
sufficiently large $n$

$$
c\log n\le\min\{P(n),C(n)\}\le\max\{P(n),C(n)\}\le n^{1/3}(\log n)^A.
$$

- **High connectivity.** The logarithmic lower bound holds for bipartite
  graphs of any prescribed connectivity.
- **All ends at once.** In a two-connected graph one set within the upper
  bound meets all paths longest between their own ends and all cycles longest
  through a given edge.
- **Packing.** If a family of such paths and cycles has at most $p$ pairwise
  disjoint members, the bound is $p(n/p)^{1/3}(\log(n/p))^A$ for large $n/p$.

## Checking the proofs

With [elan](https://github.com/leanprover/elan) and Python 3 installed, run
this in either `lean` folder.

```sh
python3 verify.py --cache
```

The README in each folder lists the theorems and says what is formalized.
