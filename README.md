# The Szemerédi–Petruska conjecture in Lean 4

This repository contains a complete formal proof of the Szemerédi–Petruska conjecture for all `m ≥ 1`, of
the theorems that it is built from, of the description of all cases of equality, and of Eckhoff's
conjecture on convex sets in the plane, which follows from it.

The informal proof is in the preprint *A proof of the Szemerédi–Petruska conjecture* by XunDi Bai,
[doi:10.5281/zenodo.25513378](https://doi.org/10.5281/zenodo.25513378). The preprint has not been
refereed by a journal.

## The result

A `3`-uniform hypergraph is a set of three-element sets, its edges. A clique is a set of vertices all of
whose triples are edges.

**Conjecture (Szemerédi and Petruska, 1972).** Let the largest cliques of a `3`-uniform hypergraph on `n`
vertices have `n - m` vertices, `m ≥ 1`, and let no vertex belong to all of them. Then
`n ≤ (m + 2).choose 2`.

The statements that a reader has to check are in [`Challenge.lean`](Challenge.lean). There are twelve
theorems. The first five are the conjecture, the parts of its proof and Eckhoff's conjecture.

| Theorem | Statement |
|---|---|
| `SP.szemeredi_petruska` | the conjecture above |
| `SP.main` | a `3`-uniform `τ`-critical hypergraph with transversal number `t` has at most `(t + 2).choose 2` vertices |
| `SP.decomposition` | the vertices of such a hypergraph are covered by a linear family of edges and by pairwise disjoint complete `3`-uniform hypergraphs on four vertices, which are also disjoint from the edges of the family |
| `SP.graph_bound` | if for every edge `xy` of a finite graph some set of at most `T - 1` vertices avoids `x` and `y` and meets every other edge, then the number of edges plus the number of non-isolated vertices is at most `(T + 2).choose 2` |
| `SP.eckhoff` | let a finite family of at least `(m + 2).choose 2` convex sets in the plane be given, `m ≥ 1`; if for every `(m + 2).choose 2` of them some point is common to all but at most `m - 1` of them, then some point is common to all but at most `m - 1` members of the whole family |

The other seven describe the common part of the largest cliques, the sharpness of the bound and the cases
of equality.

| Theorem | Statement |
|---|---|
| `SP.card_common_ge` | if the largest cliques of a `3`-uniform hypergraph on `n` vertices have `n - m` vertices, `m ≥ 1`, then at least `n - (m + 2).choose 2` vertices are in all of them |
| `SP.bound_attained` | for every `m ≥ 1` there is a hypergraph with `(m + 2).choose 2` vertices as in the conjecture |
| `SP.least_defect` | for `n ≥ 7` the least `m` for which there is a hypergraph on `n` vertices as in the conjecture is the least `m` with `n ≤ (m + 2).choose 2` |
| `SP.least_defect_asymptotic` | this `m` satisfies `m < √(2n) < m + 2` |
| `SP.graph_extremal` | a graph with equality in `SP.graph_bound` is, up to isolated vertices, the complete graph with `T + 1` vertices, or `T = 3` and it is the cycle with five vertices, or it consists of `k` disjoint stars with `s` leaves each, `T + 1 = k + s`, `s = k` or `s = k - 1` |
| `SP.extremal` | a hypergraph with equality in `SP.main` is `K_{t+1}⁺`, or `t = 2` and it is `(2K₂)⁺`, or `t = 3` and it is `C₅⁺`; here `Δ⁺` arises from the graph `Δ` when every edge is enlarged by a new vertex of its own |
| `SP.structure_unique` | for `m ≥ 4` there is, up to the names of the elements, only one `(n, m)`-structure with `n = (m + 2).choose 2` elements |

An `(n, m)`-structure (Jobson, Kézdy, Pervenecki 2019; Kézdy, Lehel 2023) is a minimal family of largest
cliques with empty intersection; the exact conditions are the fields of `SP.IsStructure`.

A transversal of a hypergraph is a set of vertices that meets every edge. The transversal number is the
size of a smallest transversal. A hypergraph is `τ`-critical if the deletion of any edge makes the
transversal number smaller.

## Comparison with the conjecture in the literature

**The paper of 1972.** Szemerédi and Petruska consider a family of `k`-element subsets of an `n`-element
set with empty intersection such that every set with `k + 1` elements contains a triple that is in no
member of the family, and put `m = n - k`. They prove `n ≤ 8m² + 3m` and give examples with
`n = (m + 2).choose 2`. They do not write the inequality `n ≤ (m + 2).choose 2`. They call an asymptotic
form of it "a reasonable conjecture" and write that they believe their construction to be extremal. The
exact inequality is the form that later papers call the Szemerédi–Petruska conjecture.

**Later papers.** Jobson, Kézdy and Lehel state the conjecture for a `3`-uniform hypergraph of order `n`
with clique number `k = n - m` whose largest cliques have empty intersection. This is
`SP.szemeredi_petruska`. Some papers add technical conditions: `k ≥ 3`, every vertex is in some member of
the family, or the family is minimal. The Lean statement has none of them, so it implies those versions.

**How the hypotheses are written.** `hmax` says that every clique has at most `n - m` vertices. `hinter`
says that for every vertex `v` there is a clique with exactly `n - m` vertices that does not contain `v`.
Together they say that the largest cliques have `n - m` vertices and that no vertex is in all of them.
The subtraction is that of natural numbers. If `m ≥ n`, then `hmax` forces `n = 0`, and the statement is
trivial. The members of `G` with a number of elements different from three play no role.

**The equivalent form.** `SP.main` is the form of Gyárfás, Lehel and Tuza (1982). Kézdy and Lehel (2023)
give a detailed proof that the two forms are equivalent. Only the direction from `SP.main` to the
conjecture is needed here, and only this direction is formalised.

## Earlier results

| Bound for `n` | Source |
|---|---|
| `8m² + 3m` | Szemerédi, Petruska 1972 |
| `2m² + m` | Gyárfás, Lehel, Tuza 1982 |
| `3m²/4 + m + 1` | Tuza, personal communication reported by Jobson, Kézdy and Pervenecki (2019) |
| `(m + 2).choose 2 + O(m^(5/3))` | Kézdy, Lehel 2023 |
| `(m + 2).choose 2 + m - 1` | Zhou, preprint of September 2026; we have not checked its proof |
| `(m + 2).choose 2` for `m = 2, 3, 4` | Jobson, Kézdy, Lehel 2021 |

* For `τ`-critical graphs the bound of `SP.graph_bound` is a theorem of Gyárfás and Lehel (2021). The
  hypothesis of `SP.graph_bound` is weaker.
* Linear families of edges that cannot be extended were used by Abu-Khzam (2010) in an algorithm for the
  hitting set problem.
* Eckhoff's conjecture was deduced from the Szemerédi–Petruska conjecture by Jobson, Kézdy and Lehel
  (2021). For `m = 1` it is Helly's theorem in the plane.

We searched the literature (arXiv, zbMATH Open, Semantic Scholar, Zenodo, alphaXiv, GitHub, MathOverflow
and the web) in December 2026 and found no earlier proof of the conjecture for all `m` and no earlier
formal proof. A
formal statement without a proof was proposed for the
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/pull/10107) collection. We
did not search MathSciNet. Full references are in [`formalization.yaml`](formalization.yaml).

## What is not formalised

* the direction of the equivalence of Gyárfás, Lehel and Tuza that the proof does not need;
* the converse of `SP.extremal`: that `K_{t+1}⁺`, `(2K₂)⁺` and `C₅⁺` are `τ`-critical and give equality.
  `SP.bound_attained` shows that the bound of the conjecture itself is attained;
* the enumeration of small cases by computer (Remark 7.5 of the preprint). The proofs do not use it.

`(m + 2).choose 2` is not claimed to be the best possible number in `SP.eckhoff`. For `m = 4` the smallest
number is `14` and not `15`, by Jobson, Kézdy and Lehel (2021).

## The proof

1. **Decomposition** (`SzemerediPetruska/Decomp.lean`). Take a linear family of edges that covers as many
   vertices as possible. If a vertex `w` is not covered, an edge that contains `w` can replace a member of
   the family, so that `w` is covered and exactly one other vertex is not. Sequences of such exchanges
   lead to a set of four vertices all of whose triples are edges. Every transversal contains at least two
   vertices of such a set.
2. **Graphs** (`SzemerediPetruska/Graph.lean`). `SP.graph_bound` is proved by induction on `T`. Every step
   contracts one edge. Graphs with and without vertices of degree one are treated separately.
3. **The bound** (`SzemerediPetruska/Main.lean`). Take a smallest part of the linear family that covers the
   same vertices. Every member of it has a vertex that is in no other member. Delete this vertex; the
   pairs that remain are the edges of a graph to which `SP.graph_bound` applies.
4. **The conjecture and the plane** (`SzemerediPetruska/Conjecture.lean`). The complements of the cliques
   of `G` are the transversals of the hypergraph of all triples that are not in `G`. A minimal
   subhypergraph with transversal number `m` is `τ`-critical and contains every vertex. For Eckhoff's
   conjecture the hypergraph consists of the triples of convex sets with no common point, and the last
   step is Helly's theorem from Mathlib.

5. **Equality in the graph bound** (`SzemerediPetruska/GraphExtremal.lean`). The induction of step 2 is
   followed again with the additional information that every estimate is an equality.
6. **Equality for hypergraphs** (`SzemerediPetruska/Extremal.lean`, `SzemerediPetruska/Structures.lean`).
   If the bound of step 3 is attained, the four-element sets of step 1 do not occur and the graph of step 3
   is one of the graphs of step 5. Stars with two or more leaves are impossible, because then some edge
   that misses all centres would need at least four vertices. In the other cases the linear family is the
   whole hypergraph.
7. **The least defect** (`SzemerediPetruska/Cliques.lean`, `SzemerediPetruska/Piercing.lean`). The examples
   come from proper edge colourings of complete graphs with a prescribed number of colours.

The formal proof of the graph bound differs from the written one in two places. For graphs without
vertices of degree one there is no division into bipartite and non-bipartite graphs. For graphs with
such vertices one of them is chosen at every neighbour, instead of working with all of them. The formal
proof of `SP.graph_extremal` also has fewer cases than the written one.

`SzemerediPetruska/Check.lean` shows with three small examples that the hypotheses can be satisfied. The
first one, with three vertices and `m = 1`, has equality in the bound. The third one is a
`(6, 2)`-structure.

## Files

| File | Content |
|---|---|
| `Challenge.lean` | definitions and statements, for the reader |
| `Solution.lean` | re-exports the proved theorems |
| `SzemerediPetruska/` | the proofs |
| `comparator.json` | the list of the compared theorems |
| `formalization.yaml` | sources, authorship, use of AI, review |
| `scripts/` | local checks, from the Palomar template |

## Build and check

The project uses Lean `v4.37.1` and Mathlib `v4.37.1`.

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh   # Linux, needs bubblewrap
```

The proofs contain no `sorry` and no `native_decide`, and use only the axioms `propext`,
`Classical.choice` and `Quot.sound`. `Challenge.lean` contains one intended `sorry` for each statement.

## Authorship and use of AI

XunDi Bai set the aim, directed the work and decided what is published. The proof was found, and the
preprint, the Lean files and this text were written, by Claude (Anthropic), in the versions Claude Opus
5.5 and Claude Opus 5.6. The first five theorems are also contained, for an older version of Mathlib, in the
Lean archive of the preprint; a clean build of that archive, run by the author on 23 December 2026,
completed with no errors and no warnings. The other seven theorems were formalised after the preprint. The
informal proof was reviewed by AI in separate sessions, and the author read the written proofs of the
results that the preprint calls not formalised line by line with the help of an AI tool. There has been no
peer review.

## Licence

Apache License 2.0, see [`LICENSE`](LICENSE).
