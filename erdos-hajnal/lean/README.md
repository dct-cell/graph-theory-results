# Counterexamples to the Erdős–Hajnal conjecture

[Theorem 1.2](ErdosHajnal/MainTheorem.lean) · [Corollaries](ErdosHajnal.lean)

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
Random choices are replaced by counting. In Section 4.4 the bounds for the two
orders are multiplied, whereas the paper takes the better one.

| Paper | File | Declaration |
| --- | --- | --- |
| Tokens and rotations | [Rotation](ErdosHajnal/Rotation.lean) | `AdmitsRotation` |
| Figure 1 | [Examples](ErdosHajnal/Examples.lean) | `cycle_admitsRotation`, `subdividedStar_admitsRotation` |
| Proposition 2.1 | [Criterion](ErdosHajnal/Criterion.lean) | `proposition_2_1` |
| Construction 3.1, Lemma 3.2 | [Construction](ErdosHajnal/Construction.lean) | `G₀`, `G₁`, `lemma_3_2` |
| Proposition 3.3 | [Degree](ErdosHajnal/Degree.lean) | `proposition_3_3` |
| Lemma 3.4 and the random subset | [Cliques](ErdosHajnal/Cliques.lean) | `lemma_3_4`, `exists_subset_clique_lt` |
| Section 4.1 | [Classes](ErdosHajnal/Classes.lean) | `Choice` |
| Proposition 4.1 | [Neighbourhood](ErdosHajnal/Neighbourhood.lean) | `proposition_4_1` |
| Lemma 4.2 | [Assignment](ErdosHajnal/Assignment.lean) | `lemma_4_2` |
| Lemma 4.3 | [Restriction](ErdosHajnal/Restriction.lean) | `lemma_4_3` |
| Section 4.4 | [TwoOrders](ErdosHajnal/TwoOrders.lean), [Degree](ErdosHajnal/Degree.lean) | `degree_estimate` |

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

OpenAI Codex and Claude assisted with the formalization.
