# The Szemerédi–Petruska conjecture in Lean 4

This repository contains a complete formal proof of the Szemerédi–Petruska conjecture for all `m ≥ 1`, of
the theorems that it is built from, and of Eckhoff's conjecture on convex sets in the plane, which follows
from it. It also contains a formal proof that every case of equality has one of a few explicit forms. The
converse, that all these forms do give equality, is not formalised (see
[below](#what-is-not-formalised)).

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
| `SP.structure_unique` | for `m ≥ 4` every `(n, m)`-structure with `n = (m + 2).choose 2` elements is, up to the names of the elements, one explicit family of sets |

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
* the converse of `SP.graph_extremal`: that the graphs in its list satisfy the hypothesis and give
  equality;
* the converse of `SP.structure_unique`: that the family of sets in its conclusion is an
  `(n, m)`-structure for every `m ≥ 4`. `Check.lean` contains the case `m = 2`;
* the enumeration of small cases by computer (Remark 7.5 of the preprint). The proofs do not use it.

`(m + 2).choose 2` is not claimed to be the best possible number in `SP.eckhoff`. For `m = 4` the smallest
number is `14` and not `15`, by Jobson, Kézdy and Lehel (2021).

## The proof

This is the proof as it is carried out in Lean. In steps 1, 3 and 6, `H` is a `3`-uniform `τ`-critical
hypergraph with transversal number `t`.

1. **Decomposition** (`SzemerediPetruska/Decomp.lean`). Take a linear family of edges of `H` that covers as
   many vertices as possible. If a vertex `w` is not covered, an edge that contains `w` can replace a
   member of the family. Then `w` is covered, exactly one vertex of the old member is not, and the new
   family is again linear and as large. By criticality `w` lies in a smallest transversal. This is used to
   show that some member consists only of vertices that can be uncovered by sequences of such exchanges,
   and that a sequence of exchanges leads to a member that forms, together with the uncovered vertex, a
   set of four vertices all of whose triples are edges. Call such a set a block. Among the families that
   cover as many vertices as possible, choose one for which the largest number of uncovered vertices
   belong to blocks. Then every uncovered vertex belongs to a block, the blocks are disjoint, and they are
   disjoint from the other members of the family.

2. **The graph bound** (`SzemerediPetruska/Graph.lean`). `SP.graph_bound` is proved by induction on `T`.
   For `T = 0` there are no edges. For an edge `xy` let `a` be the number of the other neighbours of `x`
   and `y`, let `b` be the number of the leaves (vertices of degree one) among them, and let `c` be `0` if
   `x` and `y` have a common neighbour and `1` otherwise. The bounds for `T` and `T - 1` differ by
   `T + 1`. There are three branches.
   * *Contraction.* Suppose that `a + b + c ≤ T - 1` for some edge `xy`. Contract `xy`, where the merged
     vertex keeps only the common neighbours of `x` and `y`. The new graph satisfies the hypothesis for
     `T - 1`. At most `a + 1` edges and at most `1 + b + c` non-isolated vertices are lost, together at
     most `T + 1`, and the induction hypothesis applies.
   * *Deletion of edges at leaves.* Suppose that no edge can be contracted in this way and that there is a
     leaf. If `T = 1`, the graph has only one edge. Let `T ≥ 2`, and let `A` be the set of the vertices
     that are adjacent to a leaf. The proof shows that every edge has exactly one end in `A` and that
     `2|A| ≤ T + 1`. For every vertex in `A` delete the edge to one of its leaves. The new graph satisfies
     the hypothesis for `T - 1`, at most `|A|` edges and `|A|` non-isolated vertices are lost, and the
     induction hypothesis applies.
   * *Direct counting.* Suppose that no edge can be contracted in this way and that there are no leaves.
     Then there are no triangles, and either there are at most `T + 1` non-isolated vertices, or all of
     them have the same degree `d`, where `2d = T + 1`, and there are at most `3d - 1` of them. In both
     cases the bound follows by counting the edges. The induction hypothesis is not used.

3. **The bound for hypergraphs** (`SzemerediPetruska/Main.lean`). Let `F` be the linear family and let `k`
   be the number of the blocks of step 1. Let `U` be the set of the vertices that are covered by `F`.
   * *The graph.* Take a smallest subfamily of `F` that covers `U`. Every member `f` of it has a private
     vertex, which is in no other member. Delete the private vertex from `f`; two vertices remain. These
     pairs are different for different members, because `F` is linear. They are the edges of a graph, and
     every vertex in `U` is a vertex of this graph or the private vertex of some member. So `|U|` is at
     most the number of edges plus the number of vertices of the graph.
   * *The hypothesis of the graph bound.* Let `p` be the pair of the member `f`. Because `H` is critical,
     there is a set `S` of at most `t - 1` vertices that avoids `f` and meets every other edge of `H`. Every
     block has at least two vertices in `S`, because `S` meets all its triples. So at most `t - 1 - 2k`
     vertices of `S` are in `U`. If one of them is the private vertex of a member `g`, replace it by a
     vertex of the pair of `g` that is not in `p`. The result is a set of at most `t - 1 - 2k` vertices
     that avoids `p` and meets all other pairs.
   * *Conclusion.* `SP.graph_bound` with `T = t - 2k` gives `|U| ≤ (t - 2k + 2).choose 2`. The blocks
     contain at most `4k` further vertices, and `2k ≤ t`, because a transversal with `t` vertices has at
     least two vertices in every block. The inequality
     `(t - 2k + 2).choose 2 + 4k ≤ (t + 2).choose 2` completes the proof of `SP.main`.

4. **The conjecture and the plane** (`SzemerediPetruska/Conjecture.lean`, `SzemerediPetruska/Cliques.lean`).
   * *The conjecture.* The complements of the cliques of `G` are the transversals of the hypergraph of all
     triples that are not in `G`. So all transversals of this hypergraph have at least `m` vertices. A
     minimal subhypergraph with this property is `τ`-critical with transversal number `m`. It contains
     every vertex `v`: otherwise take the complement of a largest clique that does not contain `v` and
     delete `v` from it; this would be a transversal with `m - 1` vertices. Now `SP.main` gives the bound.
     The same argument shows that this subhypergraph contains every vertex that is not in all largest
     cliques, which gives `SP.card_common_ge`.
   * *Eckhoff's conjecture.* Consider the hypergraph whose vertices are the members of the family and whose
     edges are the triples of members that have no common point. Suppose that it has no transversal with
     at most `m - 1` elements. Then it contains a `τ`-critical subhypergraph `H'` with transversal number
     `m`. By `SP.main`, `H'` has at most `(m + 2).choose 2` vertices. The family has at least so many
     members, so the vertex set of `H'` can be extended to a subfamily with exactly `(m + 2).choose 2`
     members. By hypothesis some point `p` is common to all but
     at most `m - 1` members of this subfamily. The members that do not contain `p` form a transversal of
     `H'`, because the three members of an edge of `H'` have no common point. This transversal has at most
     `m - 1` elements, a contradiction. So there is a transversal `D` with at most `m - 1` elements. After
     the deletion of `D` at least three members remain, and any three of them have a common point. By
     Helly's theorem in the plane, from Mathlib, all the remaining members have a common point.

5. **Equality in the graph bound** (`SzemerediPetruska/GraphExtremal.lean`). The proof is by induction on
   `T` with the branches of step 2. For `T = 1` the graph is a single edge.
   * *Contraction.* If some edge can be contracted as in step 2, then the contracted graph has equality for
     `T - 1`, and all estimates of step 2 for this edge are equalities. By the induction hypothesis, which
     is the classification for `T - 1`, the contracted graph is in the list. If it is complete, then `G` is
     complete or, for `T = 2`, consists of two disjoint edges. It cannot be the cycle with five vertices.
     If it consists of at least two stars, then `G` consists of one star more.
   * *The other branches* are treated directly, without the classification for `T - 1`. If no edge can be
     contracted and there is a leaf, then equality in the estimates of step 2 (which use the bound for
     `T - 1`) gives `2|A| = T + 1`, and `G` consists of `|A|` stars with `|A|` leaves each. If there are no
     leaves, then the counts of step 2 leave only the case `d = 2`, `T = 3` with five vertices, and `G` is
     the cycle with five vertices.

6. **Equality for hypergraphs** (`SzemerediPetruska/Extremal.lean`, `SzemerediPetruska/Structures.lean`).
   If the bound of step 3 is attained, then `k = 0`, because the last inequality of step 3 is strict for
   `k ≥ 1`, and the graph of step 3 is one of the graphs of step 5 with `T = t`. Two or more stars with two
   or more leaves each are impossible: there are fewer than `t` centres, so some edge of `H` misses all of
   them, and this edge would need at least two vertices for each star. In the other cases every vertex
   cover of the graph has at least `t` vertices. So the subfamily of step 3 has no transversal with fewer
   than `t` vertices and, by criticality, it is the whole hypergraph `H`. This gives `SP.extremal`. For
   `SP.structure_unique`, the triples that are in no member of the structure contain a `τ`-critical
   hypergraph with transversal number `m` that covers all elements. It is `K_{m+1}⁺` by `SP.extremal`, and
   the complements of the members of the structure are transversals of it with `m` elements. This alone
   does not determine the members, because any `m` of the `m + 1` vertices of `K_{m+1}` are also such a
   transversal. But the intersection of the members is empty, so for every edge `ij` some member does not
   contain the element that is named by `ij`. The complement of this member is a transversal with `m`
   elements that contains `ij`, so it consists of `ij` and of all vertices of `K_{m+1}` except `i` and
   `j`. Hence the member is `N_{ij} = {i, j} ∪ {all edges different from ij}`, and all sets `N_{ij}` are
   members. For `m ≥ 4` their intersection is already empty. Every proper non-empty subfamily of the
   structure has a common element, so there are no other members.

7. **The least defect** (`SzemerediPetruska/Piercing.lean`). Let the edges of the complete graph with
   `m + 1` vertices be properly coloured with exactly `c` colours. The vertices and the colours together
   carry the hypergraph of the triples `{i, j, colour of ij}`. Its transversal number is `m`, and every
   vertex is in a transversal with `m` elements. So its complement is a hypergraph on `m + 1 + c` vertices
   as in the conjecture. If all edges have different colours, this gives `SP.bound_attained`. For
   `m ≥ 4` the colours `i + j` modulo `m + 1` give a proper colouring with at most `m + 1` colours, and for
   `m = 3` there is one with three colours. Giving a new colour to one edge at a time, one obtains all
   numbers of colours from `m.choose 2` to `(m + 1).choose 2`. This gives the examples for
   `SP.least_defect`; that `m` cannot be smaller follows from `SP.card_common_ge`.

### Finite checks inside the proof

Two finite facts in the proof are verified by evaluation, with Lean's `decide`:

* every vertex cover of the cycle with five vertices has at least three vertices
  (`SP.c5_cover` in `GraphExtremal.lean`). It is used in step 5, to exclude the cycle as the contracted
  graph, and in step 6, for the case `C₅⁺`;
* the colouring of the edges of `K₄` in the case `m = 3` of step 7 is proper and has exactly three
  colours (`SP.colouring_base` in `Piercing.lean`).

Otherwise `decide` is used only for numerical identities such as `(4).choose 2 = 6` and for the examples
in `Check.lean`. These checks are part of the formal proof and are accepted by the kernel. They have
nothing to do with the enumeration of small hypergraphs by computer that the preprint reports in its
Remark 7.5. That enumeration is an independent test outside Lean, and no proof depends on it.

### Differences from the written proof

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
