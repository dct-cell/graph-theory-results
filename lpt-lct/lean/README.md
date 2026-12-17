# Transversal numbers of longest paths and cycles

[Paper](../lptlct.pdf) · [Lean entry point](LPTLCT.lean) · [Extremal functions](LPTLCT/Extremal.lean)

The statements and proofs use Lean 4.35.0 and the mathlib revision pinned in
`lake-manifest.json`. The theorem names below are relative to `LargeTransversals`,
except for the independent results in `PolyRail`.

## Start with the question

- [`no_uniform_bound`](LPTLCT.lean) negates a constant bound for all connected
  graphs. Its statement uses simple paths and their lengths.
- [`unbounded`](LPTLCT.lean) fixes a positive connectivity and a budget. For
  every sufficiently large order it produces a bipartite graph of exactly that
  connectivity. Every set within budget misses a longest path and a longest
  cycle in that same graph.
- [`every_pair_and_edge`](LPTLCT/Packing/Main.lean) gives one set for all
  pairs of distinct ends and all prescribed cycle edges in a two-connected graph.
- [`packing_bounds`](LPTLCT/Packing/Main.lean) allows disjoint paths and cycles.
  The parameter is the largest number of pairwise vertex-disjoint members.
- [`bounds`](LPTLCT.lean) gives a constant $c>0$ such that, for each
  $\varepsilon>0$ and all sufficiently large $n$, both extremal functions
  lie between $c\log n$ and $n^{1/3+\varepsilon}$.
  [`Extremal.order_spec`](LPTLCT/Extremal.lean) identifies the path parameter
  with the least positive integer for which a set of exactly that size
  always works.

## Build

With [elan](https://github.com/leanprover/elan) installed, open this directory
and run

```sh
lake exe cache get
lake --wfail build
```

The first command downloads the mathlib cache. The second compiles the
project with warnings treated as errors. A minimal example in a separate
Lean file in this project is

```lean
import LPTLCT

#print LargeTransversals.LongestPath
#check LargeTransversals.no_uniform_bound
#print axioms LargeTransversals.bounds
```

## Replay the proofs

The optional verifier requires Python 3 and its standard library. Starting
from a fresh checkout, run

```sh
python3 verify.py --cache
```

This fetches the cache for the imported mathlib modules, builds the project,
exports the transitive proof dependencies of 60 named theorems, checks the
axiom list and calls `leanchecker --from-export`. Without `--cache` it skips
the cache download. Add `--serial` to build one local module at a time on
a machine with limited memory. The temporary export is removed on exit.

The exported declarations use only `propext`, `Classical.choice` and
`Quot.sound`. The proof of the auxiliary graph existence statement and the
search and closing arguments are included.

## Guide to the paper

| Statement | File and declaration |
| --- | --- |
| Theorem 1.1, pairwise intersecting families with the stated optimality | [Upper.Main](LPTLCT/Upper/Main.lean) · `Upper.intersecting_upper` |
| Connected and two-connected graphs | [LPTLCT](LPTLCT.lean) · `walk_upper`, `joint_upper_strict` |
| Theorem 1.2, explicit order thresholds | [Lower.Parameters](LPTLCT/Lower/Parameters.lean) · `prescribed_lower`, `lower_bounds_full` |
| Corollary 1.3 and the logarithmic bounds | [LPTLCT](LPTLCT.lean) · `fixed_connectivity` and [Lower.Parameters](LPTLCT/Lower/Parameters.lean) · `Lower.simultaneous` |
| Connectivity four | [Lower.Main](LPTLCT/Lower/Main.lean) · `four_connected` |
| Auxiliary graph of pairs | [Lower.AuxiliaryGraphs](LPTLCT/Lower/AuxiliaryGraphs.lean) · `Aux.exists_good` |
| Dense and high-girth constructions | [Lower.Main](LPTLCT/Lower/Main.lean) · `Lower.dense_bound`, `Lower.girth_bound` |
| Three contacts on a path | [Upper.Rail.Theorems](LPTLCT/Upper/Rail/Theorems.lean) · `PolyRail.three_contacts`, `Upper.Rail.three` |
| Matching between two paths | [Upper.Rail.Theorems](LPTLCT/Upper/Rail/Theorems.lean) · `PolyRail.two_rails`, `Upper.Rail.bcps` |
| Two roles in the exchange argument | [Upper.Wiring.Conclusion](LPTLCT/Upper/Wiring/Conclusion.lean) · `Upper.Search.Wiring.parity`, `terminals` |
| Separation from prescribed intervals | [Upper.Closing.Separation](LPTLCT/Upper/Closing/Separation.lean) · `Upper.Search.CubeSeparate.separate` |
| Counting exits | [Upper.Closing.Advance](LPTLCT/Upper/Closing/Advance.lean) · `Upper.Cube.endgame` |
| Iteration of the exit lemma | [Upper.Sectors.Iteration](LPTLCT/Upper/Sectors/Iteration.lean) · `Upper.Cube.noArms` |
| From the iteration to a power bound | [Upper.Initial](LPTLCT/Upper/Initial.lean) · `Upper.Cube.exponent_of_iteration` |
| Paths with all choices of ends | [Packing.Cover](LPTLCT/Packing/Cover.lean) · `Upper.Packing.shorten_all` |
| Affine bound for arbitrary packings | [Packing.Cover](LPTLCT/Packing/Cover.lean) · `Upper.Packing.transfer` |
| Prescribed packing and covering numbers | [Packing.Lower](LPTLCT/Packing/Lower.lean) · `Upper.Packing.prescribed` |

The lower bound uses [finite supports of genuine walks](LPTLCT/Lower/Foundation.lean).
The ordinary parameters `lpt`, `lct` and `joint` are defined in
[Lower.Parameters](LPTLCT/Lower/Parameters.lean). The theorem
`lower_bounds_full` retains the edge and mixed ground sets and the multiple
and fractional transversal statements. The degree and girth alternatives
can use different graphs.

For the upper bound, [Upper.Conclusion](LPTLCT/Upper/Conclusion.lean) defines
`Upper.Exponent`. The predicate [`Upper.Deficit`](LPTLCT/Upper/Intersection.lean)
with parameter zero permits paths longest between their specified ends and
cycles longest in the ambient graph. [Upper.Main](LPTLCT/Upper/Main.lean)
applies the iteration to the proved exit lemma. The resulting theorem
needs no hypothesis about a search, a routing algorithm or a graph
construction.

For the extension to cycles longest through a specified edge,
[open the cycle at that edge](LPTLCT/Packing/Cuts.lean) using
`Upper.Packing.through_edge`. The support satisfies `Upper.Deficit` with
parameter zero. The packing and covering theorem therefore needs no
restriction on which edge is specified for each cycle.

In the ordered path estimates the finite conclusions are stated as
`PolyRail.MatchingGoal` and `PolyRail.ThreeGoal`. They keep prescribed
ends and use fourth and fifth powers of the binary logarithm, respectively.
The asymptotic versions for every fixed positive exponent loss follow
from these finite statements.
