# Counterexamples to the Erdős–Hajnal conjecture

[All statements](ErdosHajnal.lean) · [Theorem 1.2](LongHoles/Main.lean) · [Six-cycle](Six/Main.lean) · [Build](#build)

This is a Lean 4 formalization of the results of the paper
*Counterexamples to the Erdős–Hajnal conjecture*. It also contains a proof
for the six-cycle $C_6$ and the tree $S_{2,2,2}$, which the paper does not
treat. The PDF of the paper will be added to this repository. The work has
not been peer reviewed.

The conjecture ([Erdős problem 61](https://www.erdosproblems.com/61)) says
that for every graph $H$ there is $\varepsilon>0$ such that every
$n$-vertex graph with no induced copy of $H$ has a clique or an independent
set of size at least $n^\varepsilon$.

Place three tokens on pairwise nonadjacent vertices of $H$. A token may
slide to an adjacent unoccupied vertex if the three occupied vertices remain
pairwise nonadjacent. The graph $H$ *admits a rotation* if some sequence of
slides moves tokens from $x_1,x_2,x_3$ to $x_2,x_3,x_1$, respectively.

**Theorem 1.2.** For every sufficiently large $n$ there is an $n$-vertex
graph $G$ with

$$
\max\lbrace\omega(G),\alpha(G)\rbrace<\exp\bigl((\log n)^{99/100}\bigr)
$$

that has no induced copy of any graph $H$ which admits a rotation.

So the conjecture fails for every such $H$, in particular for every cycle of
length at least seven. No rotation exists on $C_6$. A different construction
gives the following result.

**Theorem.** For every $\varepsilon>0$ there is a constant $K$ such that for
every sufficiently large $n$ some $n$-vertex graph $G$ with $\alpha(G)\le K$
and $\omega(G)<n^\varepsilon$ has no induced cycle of length at least six and
no induced $S_{2,2,2}$.

Here $S_{2,2,2}$ is obtained from the star $K_{1,3}$ by subdividing each edge
once. The conjecture therefore fails for $C_6$ and for $S_{2,2,2}$.

## Statements

The file [ErdosHajnal.lean](ErdosHajnal.lean) restates the results in the
order of the paper. The names below are relative to `ErdosHajnal`.

| Result | Declaration |
| --- | --- |
| Theorem 1.2 | `theorem_1_2` |
| Conjecture 1.1 is false | `conjecture_1_1_false` |
| It fails for $H$ and $\overline H$ if $H$ admits a rotation | `rotation_fails`, `rotation_fails_compl` |
| Corollary 1.3, cycles of length at least seven | `corollary_1_3_cycles` |
| Corollary 1.3, trees that contain the subdivision of $K_{1,4}$ | `corollary_1_3_trees` |
| No polynomial bound for the chromatic number | `no_polynomial_bound` |
| No rotation on $C_6$ | `six_cycle_no_rotation` |
| Graphs with no induced $C_\ell$ for $\ell\ge6$ and no induced $S_{2,2,2}$ | `six_cycle_and_S222` |
| The conjecture fails for $C_6$ and for $S_{2,2,2}$ | `six_cycle_fails`, `S222_fails` |

Corollary 1.3 says that the conjecture fails for almost all trees. This uses
the theorem that almost every tree contains the subdivision of $K_{1,4}$. The
paper cites that theorem from the literature, and it is not formalized here.

`H ↪g G` is an embedding that preserves adjacency and nonadjacency, that is,
an induced copy of $H$ in $G$. `∀ᶠ n in atTop` means for all sufficiently
large $n$. The clique and independence numbers are `SimpleGraph.cliqueNum`
and `SimpleGraph.indepNum` from mathlib.

For the six-cycle, [Six/Hexagon.lean](Six/Hexagon.lean) also gives two
statements in which the induced six-cycle is written out. The first lists its
six edges and nine nonedges. The second uses only a symmetric irreflexive
relation on $n$ elements and no graph library.

## Build

The project uses Lean 4.35.0 and the mathlib revision pinned in
`lake-manifest.json`. With [elan](https://github.com/leanprover/elan)
installed, run the following in this directory.

```sh
lake exe cache get
lake --wfail build
lake env lean Audit.lean
```

The first command downloads the mathlib cache, the second compiles the
project with warnings treated as errors, and the third lists the axioms used.
Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

With Python 3, all checks can be run together.

```sh
python3 verify.py --cache
```

The script builds the project and checks the axioms of every theorem. It then
checks that `conjecture_1_1_false` proves the negation of the statement in
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/61.lean),
and replays the exported proofs with `leanchecker`.

## The proof of Theorem 1.2

The Lean proof has the same statement and the same strategy as the paper, but
it does not follow the text line by line. Its graph is the complement of the
graph in the paper, so its edges are the nonadjacent pairs there.

| Paper | Files in `LongHoles` |
| --- | --- |
| Rotations and the examples in Corollary 1.3 | [Tokens](LongHoles/Tokens.lean), [TokenExamples](LongHoles/TokenExamples.lean), [TokenLeaves](LongHoles/TokenLeaves.lean) |
| Proposition 2.1 | [Tokens](LongHoles/Tokens.lean) for rotations, [Clique](LongHoles/Clique.lean) for the independence number |
| Construction 3.1 and Lemma 3.2 | [Geometry](LongHoles/Geometry.lean), [Construction](LongHoles/Construction.lean) |
| Lemma 3.4 and the random subset | [Sampling](LongHoles/Sampling.lean) |
| Proposition 3.3 | [Degree](LongHoles/Degree.lean), [Parameters](LongHoles/Parameters.lean) |
| Proposition 4.1 | [Frequent](LongHoles/Frequent.lean), [Collision](LongHoles/Collision.lean), [Groups](LongHoles/Groups.lean) |
| Lemmas 4.2 and 4.3 | [Groups](LongHoles/Groups.lean), [Lists](LongHoles/Lists.lean), [ShortLists](LongHoles/ShortLists.lean), [Fibres](LongHoles/Fibres.lean) |
| Section 4.4 | [Conditioning](LongHoles/Conditioning.lean) |
| The final bound | [Growth](LongHoles/Growth.lean), [Main](LongHoles/Main.lean) |

The main differences are the following.

- The paper chooses one nine-element subset $K(S)$ of each set $S$ at random.
  In Lean the map for $S$ combines the maps of all nine-element subsets of $S$.
- In the paper the difference $f_S(y)_j-f_S(x)_j$ is the same vector for all
  $j\notin S$. In Lean it is a multiple of one vector, with a factor that
  depends on $j$.
- The paper takes $d=200a^8$. Lean takes $d=200a^6$, and the other parameters
  change accordingly.
- Lemma 3.4 is cited in the paper. The sampling estimate is proved in Lean.

[LongHoles/Main.lean](LongHoles/Main.lean) proves slightly more than the
paper. It excludes two further classes of graphs with the same bound.

## The six-cycle

The entry point is [Six/Main.lean](Six/Main.lean).

| Part of the proof | Files in `Six` |
| --- | --- |
| Labels on the edges and their rules | [GraphStructure](Six/GraphStructure.lean), [PrismSquare](Six/PrismSquare.lean) |
| Forbidden subgraphs and the independence number | [PrismCycle](Six/PrismCycle.lean), [CornerLong](Six/CornerLong.lean), [CornerClaw](Six/CornerClaw.lean), [CornerClique](Six/CornerClique.lean) |
| The tree of coordinates and the maps | [TreeBuild](Six/TreeBuild.lean), [Marker](Six/Marker.lean), [Direction](Six/Direction.lean), [Uniform](Six/Uniform.lean) |
| The degree estimate | [EntropyClean](Six/EntropyClean.lean), [MaskTower](Six/MaskTower.lean), [NoHits](Six/NoHits.lean), [NoHitsDegree](Six/NoHitsDegree.lean) |
| Sampling and all large orders | [SampleExists](Six/SampleExists.lean), [SamplingInterpolation](Six/SamplingInterpolation.lean) |

Two consequences are also proved. In [Six/Forest.lean](Six/Forest.lean) the
conjecture is refuted for every forest with an induced $S_{2,2,2}$. In
[Six/Necessary.lean](Six/Necessary.lean) there are two conditions that every
graph satisfying the conjecture must meet.

OpenAI Codex and Claude assisted with the formalization.
