# Transversal numbers of longest paths and cycles

[Paper](../lptlct.pdf) · [Lean entry point](LPTLCT.lean) · [Extremal functions](LPTLCT/Extremal.lean)

The statements and proofs use Lean 4.35.0 and the mathlib revision pinned in
`lake-manifest.json`. The theorem names below are relative to `LargeTransversals`,
except for the independent results in `PolyRail`.

## Start with the question

- [`OriginalQuestion.explicit_answer`](LPTLCT.lean) gives both bounds with
  $A=10^{14}$. The statement uses the
  least positive integer for which every graph admits a transversal of
  exactly that size. The two predicates `ForPaths` and `ForCycles` use
  Mathlib walks, their lengths and supports, and vertex deletion.
  `OriginalQuestion.answer` quantifies over the logarithmic exponent.

- [`no_uniform_bound`](LPTLCT.lean) negates a constant bound for all connected
  graphs. Its statement uses simple paths and their lengths.
- [`unbounded`](LPTLCT.lean) fixes a positive connectivity and a budget. For
  every sufficiently large order it produces a bipartite graph of exactly that
  connectivity. Every set within budget misses a longest path and a longest
  cycle in that same graph.
- [`polylog_every_pair_and_edge`](LPTLCT/Upper/Quantitative/Main.lean) gives one set for all
  pairs of distinct ends and all prescribed cycle edges in a two-connected graph.
- [`polylog_packing`](LPTLCT/Upper/Quantitative/Main.lean) allows disjoint paths and cycles.
  With $p$ the maximum number of pairwise vertex-disjoint members, the
  upper bound is $p(n/p)^{1/3}(\log(n/p))^A$ for $n/p$ sufficiently large.
- [`polylog_bounds`](LPTLCT/Upper/Quantitative/Main.lean) gives absolute
  constants $c,A>0$ such that for all sufficiently large $n$, both extremal
  functions lie between $c\log n$ and $n^{1/3}(\log n)^A$.
  The same exponent $A$ can be used for packing by
  [`Upper.Poly.upper`](LPTLCT/Upper/Quantitative/Bound.lean).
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
#check LargeTransversals.OriginalQuestion.explicit_answer
#print axioms LargeTransversals.OriginalQuestion.explicit_answer
```

## Replay the proofs

The optional verifier requires Python 3 and its standard library. Starting
from a fresh checkout, run

```sh
python3 verify.py --cache
```

This fetches the cache for the imported mathlib modules, builds the project,
exports the transitive proof dependencies of 90 named theorems, checks the
axiom list and calls `leanchecker --from-export`. Without `--cache` it skips
the cache download. Add `--serial` to build one local module at a time on
a machine with limited memory. The temporary export is removed on exit.

For the full audit, run

```sh
python3 verify.py --all
```

This checks the axiom dependencies of every project theorem, including
private declarations. It then replays all non-internal theorem names in
`LargeTransversals` and `PolyRail` that round-trip through the exporter's
name format. Use `--cache --all` on a fresh checkout.

The exported declarations use only `propext`, `Classical.choice` and
`Quot.sound`. The proof of the auxiliary graph existence statement and the
search and closing arguments are included.

## Guide to the paper

| Statement | File and declaration |
| --- | --- |
| Original question, exactly $t$ vertices | [LPTLCT](LPTLCT.lean) · `OriginalQuestion.explicit_answer` |
| Explicit exponent for Theorems 1.1 and 23.1 | [Quantitative.Bound](LPTLCT/Upper/Quantitative/Bound.lean) · `Upper.Poly.explicit_upper` |
| Theorem 1.1, pairwise intersecting families with the stated optimality | [Upper.Quantitative.Main](LPTLCT/Upper/Quantitative/Main.lean) · `polylog_intersecting` |
| Connected and two-connected graphs | [Upper.Quantitative.Main](LPTLCT/Upper/Quantitative/Main.lean) · `polylog_common` |
| Theorem 1.2, explicit order thresholds | [Lower.Parameters](LPTLCT/Lower/Parameters.lean) · `prescribed_lower`, `lower_bounds_full` |
| Corollary 1.3 and the logarithmic bounds | [LPTLCT](LPTLCT.lean) · `fixed_connectivity` and [Lower.Parameters](LPTLCT/Lower/Parameters.lean) · `Lower.simultaneous` |
| Connectivity four | [Lower.Main](LPTLCT/Lower/Main.lean) · `four_connected` |
| Auxiliary graph of pairs | [Lower.AuxiliaryGraphs](LPTLCT/Lower/AuxiliaryGraphs.lean) · `Aux.exists_good` |
| Dense and high-girth constructions | [Lower.Main](LPTLCT/Lower/Main.lean) · `Lower.dense_bound`, `Lower.girth_bound` |
| Three contacts on a path | [Upper.Rail.Theorems](LPTLCT/Upper/Rail/Theorems.lean) · `PolyRail.three_contacts`, `Upper.Rail.three` |
| Matching between two paths | [Upper.Rail.Theorems](LPTLCT/Upper/Rail/Theorems.lean) · `PolyRail.two_rails`, `Upper.Rail.bcps` |
| Two roles in the exchange argument | [Upper.Wiring.Conclusion](LPTLCT/Upper/Wiring/Conclusion.lean) · `Upper.Search.Wiring.parity`, `terminals` |
| Cost balls after different deletions | [Upper.Basic](LPTLCT/Upper/Basic.lean) · `Upper.costBall_bridge` |
| Forty groups and two receivers | [Search.ArrivalGrid](LPTLCT/Upper/Search/ArrivalGrid.lean) · `Upper.Search.Form.Actual.witness` |
| Two or four bases | [Search.TwoReceivers](LPTLCT/Upper/Search/TwoReceivers.lean) · `Upper.Search.Pattern.two_receivers` |
| Separation from prescribed intervals | [Upper.Closing.Separation](LPTLCT/Upper/Closing/Separation.lean) · `Upper.Search.CubeSeparate.separate` |
| One row or three rows with a common exit | [Closing.Selection](LPTLCT/Upper/Closing/Selection.lean) · `Upper.Physical.Receivers.one_more` |
| Short links by volume | [Physical.Lines](LPTLCT/Upper/Physical/Lines.lean) · `Upper.Physical.short_links` |
| Counting exits | [Quantitative.Closing](LPTLCT/Upper/Quantitative/Closing.lean) · `Upper.Poly.endgame` |
| Choosing parent columns | [Parallel.Columns](LPTLCT/Upper/Parallel/Columns.lean) · `Upper.Poly.deterministic` |
| Controlling overlaps | [Sampling.Bank](LPTLCT/Upper/Sampling/Bank.lean) · `Upper.Poly.Bank.bounds` |
| Iteration of the exit lemma | [Parallel.Iteration](LPTLCT/Upper/Parallel/Iteration.lean) · `Upper.Poly.noArms` |
| The cubic inequality | [Quantitative.Bound](LPTLCT/Upper/Quantitative/Bound.lean) · `Upper.Poly.explicit_cubic` |
| Paths with all choices of ends | [Packing.Cover](LPTLCT/Packing/Cover.lean) · `Upper.Packing.shorten_all` |
| Affine bound for arbitrary packings | [Packing.Cover](LPTLCT/Packing/Cover.lean) · `Upper.Packing.transfer` |
| Prescribed packing and covering numbers | [Packing.Lower](LPTLCT/Packing/Lower.lean) · `Upper.Packing.prescribed` |

The lower bound uses [finite supports of genuine walks](LPTLCT/Lower/Foundation.lean).
The ordinary parameters `lpt`, `lct` and `joint` are defined in
[Lower.Parameters](LPTLCT/Lower/Parameters.lean). The theorem
`lower_bounds_full` retains the edge and mixed ground sets and the multiple
and fractional transversal statements. The degree and girth alternatives
can use different graphs.

The proof takes $A=10^{14}$. The threshold on the graph order is
asymptotic. [Search.FormGrowth](LPTLCT/Upper/Search/FormGrowth.lean)
bounds the first-arrival count using 42 powers of the binary digit count.
[Quantitative.Scale](LPTLCT/Upper/Quantitative/Scale.lean) fixes the budget
`Upper.Poly.D` at $10^6$.
[Quantitative.Power](LPTLCT/Upper/Quantitative/Power.lean) defines `Upper.Poly.Cubic`
using the binary digit count and `Upper.Poly.Estimate` using the natural
logarithm. [Quantitative.Bound](LPTLCT/Upper/Quantitative/Bound.lean)
combines the initial structure, the search and the exit lemma.
[Upper.Main](LPTLCT/Upper/Main.lean) retains the consequence with
$n^{1/3+\varepsilon}$ for any fixed $\varepsilon>0$.

For the extension to cycles longest through a specified edge,
[open the cycle at that edge](LPTLCT/Packing/Cuts.lean) using
`Upper.Packing.through_edge`. The support satisfies
[`Upper.Deficit`](LPTLCT/Upper/Intersection.lean) with
parameter zero. The packing and covering theorem therefore needs no
restriction on which edge is specified for each cycle.

In the ordered path estimates the finite conclusions are stated as
`PolyRail.MatchingGoal` and `PolyRail.ThreeGoal`. They keep prescribed
ends and use fourth and fifth powers of the binary logarithm, respectively.
The asymptotic versions for every fixed positive exponent loss follow
from these finite statements.

The article treats the first generation and the later generations together.
Lean constructs the initial rows separately, keeping a third of the roots
up to rounding. The article needs only a tenth. In both proofs each step
keeps enough choices to run the next search.
