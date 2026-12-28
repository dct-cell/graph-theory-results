# Counterexamples to the Erdős–Hajnal conjecture

[Theorem 1.2](ErdosHajnal/MainTheorem.lean) · [Corollaries](ErdosHajnal.lean) · [The six-cycle](#the-six-cycle)

This is a Lean 4 formalization of the results of the paper
*Counterexamples to the Erdős–Hajnal conjecture*. The paper has not been peer
reviewed.

Place three tokens on pairwise nonadjacent vertices of a graph $H$. A token
may slide to an adjacent unoccupied vertex if the three occupied vertices
remain pairwise nonadjacent. The graph $H$ *admits a rotation* if some
sequence of slides moves tokens from $x_1,x_2,x_3$ to $x_2,x_3,x_1$,
respectively.

**Theorem 1.2.** For every sufficiently large $n$ there is an $n$-vertex
graph $G$ with

$$
\max\lbrace\omega(G),\alpha(G)\rbrace<\exp\bigl((\log n)^{99/100}\bigr)
$$

that has no induced copy of any graph $H$ which admits a rotation.

## Statements

All names are relative to the namespace `ErdosHajnal`.

| Paper | File | Declaration |
| --- | --- | --- |
| Theorem 1.2 | [MainTheorem](ErdosHajnal/MainTheorem.lean) | `theorem_1_2` |
| Conjecture 1.1 is false | [ErdosHajnal](ErdosHajnal.lean) | `conjecture_1_1_false` |
| It fails for $H$ and $\overline H$ if $H$ admits a rotation | [ErdosHajnal](ErdosHajnal.lean) | `rotation_fails`, `rotation_fails_compl` |
| Corollary 1.3, cycles of length at least seven | [ErdosHajnal](ErdosHajnal.lean) | `corollary_1_3_cycles` |
| Corollary 1.3, trees containing the subdivision of $K_{1,4}$ | [ErdosHajnal](ErdosHajnal.lean) | `corollary_1_3_trees` |
| No polynomial bound for the chromatic number | [Colouring](ErdosHajnal/Colouring.lean) | `no_polynomial_bound` |

That almost every tree contains the subdivision of $K_{1,4}$ is a theorem
from the literature. It is not formalized here.

`H ↪g G` is an embedding that preserves adjacency and nonadjacency, that is,
an induced copy of $H$ in $G$. `∀ᶠ n in atTop` means for all sufficiently
large $n$.

## Proof

The files in [ErdosHajnal](ErdosHajnal/) follow the paper section by section.
Random choices are replaced by counting. At the end of the proof of
Proposition 3.3 the bounds for the two orders are multiplied, whereas the paper
takes the better one.

| Paper | File | Declaration |
| --- | --- | --- |
| Tokens and rotations | [Rotation](ErdosHajnal/Rotation.lean) | `AdmitsRotation` |
| Figure 1 | [Examples](ErdosHajnal/Examples.lean) | `cycle_admitsRotation`, `subdividedStar_admitsRotation` |
| Proposition 2.1 | [Criterion](ErdosHajnal/Criterion.lean) | `proposition_2_1` |
| Construction 3.1, Lemma 3.2 | [Construction](ErdosHajnal/Construction.lean) | `G₀`, `G₁`, `lemma_3_2` |
| Proposition 3.3 | [Degree](ErdosHajnal/Degree.lean) | `proposition_3_3` |
| Lemma 3.4 and the random subset | [Cliques](ErdosHajnal/Cliques.lean) | `lemma_3_4`, `exists_subset_clique_lt` |
| Condition (8), Lemma 4.1 | [Classes](ErdosHajnal/Classes.lean), [Parameters](ErdosHajnal/Parameters.lean) | `Choice`, `Choice.card_largest`, `Choice.card_tuples`, `q_pow_lt` |
| Proposition 4.2 | [Neighbourhood](ErdosHajnal/Neighbourhood.lean) | `proposition_4_2` |
| Lemma 4.3 | [Assignment](ErdosHajnal/Assignment.lean) | `lemma_4_3` |
| Lemma 4.4 | [Restriction](ErdosHajnal/Restriction.lean) | `lemma_4_4` |
| Proof of Proposition 3.3 | [TwoOrders](ErdosHajnal/TwoOrders.lean), [Degree](ErdosHajnal/Degree.lean) | `degree_estimate` |

## The six-cycle

The cycle $C_6$ admits no rotation, so Theorem 1.2 does not apply to it. The
conjecture is false for $C_6$ as well. The paper states this in its closing
remark and omits the proof, which is given here.

**Theorem.** For every $\varepsilon>0$ there is a constant $K$ such that for
every sufficiently large $n$ there is an $n$-vertex graph $G$ with

$$
\alpha(G)\le K\qquad\text{and}\qquad\omega(G)\lt n^{\varepsilon}
$$

that has no induced cycle of length at least six.

The statements are in [SixCycle.lean](SixCycle.lean), in the namespace
`SixCycle`.

| Statement | Declaration |
| --- | --- |
| The theorem above | `no_long_cycle` |
| Conjecture 1.1 fails for $C_6$ | `conjecture_fails` |
| $C_6$ admits no rotation | `not_admitsRotation` |

The vertices of the complement of $G$ are words. Their positions are divided
into rows, and the rows into smaller and smaller blocks. An edge is labelled
by the rows and blocks on which its two words agree.

| Step | Files in [SixCycle](SixCycle/) |
| --- | --- |
| Three rules for the labels exclude long induced cycles in $G$ | [Labels](SixCycle/Labels.lean) |
| Definition of the graph | [Blocks](SixCycle/Blocks.lean), [Graph](SixCycle/Graph.lean) |
| The labels satisfy the rules, and $\alpha(G)$ is bounded | [Distances](SixCycle/Distances.lean), [Rules](SixCycle/Rules.lean), [Verification](SixCycle/Verification.lean) |
| Existence of the objects used in the definition | [ColouredGraph](SixCycle/ColouredGraph.lean), [AllowedPairs](SixCycle/AllowedPairs.lean), [Lists](SixCycle/Lists.lean), [Decoder](SixCycle/Decoder.lean) |
| Every large set of words has a vertex of high degree | [Entropy](SixCycle/Entropy.lean), [Rows](SixCycle/Rows.lean), [SpareBlocks](SixCycle/SpareBlocks.lean), [Families](SixCycle/Families.lean), [Hits](SixCycle/Hits.lean), [Deletion](SixCycle/Deletion.lean), [Degree](SixCycle/Degree.lean) |
| Choice of the parameters, random subset, conclusion | [Parameters](SixCycle/Parameters.lean), [Alphabet](SixCycle/Alphabet.lean), [Sampling](SixCycle/Sampling.lean), [Main](SixCycle/Main.lean) |

## Build

The project uses Lean 4.35.0 and the mathlib revision pinned in
`lake-manifest.json`. With [elan](https://github.com/leanprover/elan)
installed, run

```sh
lake exe cache get
lake --wfail build
lake env lean Audit.lean
```

The last command checks that every theorem depends only on `propext`,
`Classical.choice` and `Quot.sound`. With Python 3, `python3 verify.py --cache`
runs all checks. It also compares `conjecture_1_1_false` with the statement in
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/61.lean)
and replays the proofs with `leanchecker`.

OpenAI Codex assisted with the formalization.
