module

public import Mathlib

/-!
# The Szemerédi–Petruska conjecture

A `3`-uniform hypergraph is a finite set of three-element sets, its *edges*. A *clique* is a set of
vertices all of whose triples are edges.

**Conjecture** (Szemerédi and Petruska, 1972). Let the largest cliques of a `3`-uniform hypergraph
on `n` vertices have `n - m` vertices, `m ≥ 1`, and let no vertex belong to all of them. Then
`n ≤ (m + 2).choose 2`.

This is `SP.szemeredi_petruska`. The other theorems are the parts of the proof that are of interest by
themselves, necessary conditions for equality, and some consequences.

* `SP.main`: a `τ`-critical `3`-uniform hypergraph with transversal number `t` has at most
  `(t + 2).choose 2` vertices. Gyárfás, Lehel and Tuza (1982) observed that this is equivalent to
  the conjecture.
* `SP.decomposition`: the vertices of such a hypergraph are covered by a linear family of edges and
  by pairwise disjoint complete `3`-uniform hypergraphs on four vertices.
* `SP.graph_bound`: the bound `|E| + |V| ≤ (T + 2).choose 2`, where `V` is the set of non-isolated
  vertices, for a class of graphs that contains the `τ`-critical graphs with transversal number `T`.
  For `τ`-critical graphs it is due to Gyárfás and Lehel.
* `SP.eckhoff`: Eckhoff's conjecture on finite families of convex sets in the plane, which Jobson,
  Kézdy and Lehel deduced from the Szemerédi–Petruska conjecture.
* `SP.card_common_ge`: without the condition that no vertex is in all largest cliques, at least
  `n - (m + 2).choose 2` vertices are in all of them.
* `SP.bound_attained`: the bound of the conjecture is attained for every `m ≥ 1` (this was known).
* `SP.least_defect`, `SP.least_defect_asymptotic`: the least possible `m` for a given `n ≥ 7`.
* `SP.graph_extremal`, `SP.extremal`: every graph with equality in `SP.graph_bound` and every critical
  hypergraph with equality in `SP.main` has one of the listed forms. The converse, that all the listed
  forms satisfy the hypotheses and give equality, is not stated here.
* `SP.structure_unique`: for `m ≥ 4` every extremal `(n, m)`-structure is, up to the names of the
  elements, one explicit family of sets. Jobson, Kézdy, Pervenecki and Lehel conjectured that the
  extremal structure is unique.
-/

@[expose] public section

namespace SP

open Finset

/-! ## Cliques and the conjecture -/

/-- `S` is a clique of the hypergraph `G`: every three-element subset of `S` is an edge of `G`.

In particular every set with at most two elements is a clique. The hypergraph is given by its set
`G` of edges. Members of `G` that do not have three elements play no role in this definition. -/
def IsClique {α : Type*} (G : Finset (Finset α)) (S : Finset α) : Prop :=
  ∀ e ⊆ S, #e = 3 → e ∈ G

/-- **The Szemerédi–Petruska conjecture.** Let `G` be a `3`-uniform hypergraph on a finite vertex
set `α` whose largest cliques have `|α| - m` vertices, `m ≥ 1`, and suppose that no vertex belongs
to all largest cliques. Then `|α| ≤ (m + 2).choose 2`.

* `hmax` says that no clique has more than `|α| - m` vertices.
* `hinter` says that for every vertex `v` some clique with exactly `|α| - m` vertices does not
  contain `v`. If `α` is not empty, this also gives the existence of a clique of this size.
* Only the three-element members of `G` play a role, so `3`-uniformity need not be assumed.
* `|α| - m` is a difference of natural numbers. If `m ≥ |α|`, then `hmax` says that all cliques are
  empty, so `α` is empty, because a set with one element is a clique. The conclusion is then
  trivial. -/
theorem szemeredi_petruska {α : Type*} [Fintype α] (G : Finset (Finset α)) (m : ℕ) (hm : 1 ≤ m)
    (hmax : ∀ S, IsClique G S → #S ≤ Fintype.card α - m)
    (hinter : ∀ v, ∃ S, IsClique G S ∧ #S = Fintype.card α - m ∧ v ∉ S) :
    Fintype.card α ≤ (m + 2).choose 2 := by
  sorry

open scoped Classical in
/-- **The common part of the largest cliques.** Let `G` be a `3`-uniform hypergraph on a finite vertex
set `α` whose largest cliques have `|α| - m` vertices, `m ≥ 1`. Then at least
`|α| - (m + 2).choose 2` vertices belong to all largest cliques.

Only the three-element members of `G` play a role, so `3`-uniformity need not be assumed. -/
theorem card_common_ge {α : Type*} [Fintype α] (G : Finset (Finset α)) (m : ℕ) (hm : 1 ≤ m)
    (hmax : ∀ S, IsClique G S → #S ≤ Fintype.card α - m) :
    Fintype.card α - (m + 2).choose 2 ≤
      #(univ.filter fun v => ∀ S, IsClique G S → #S = Fintype.card α - m → v ∈ S) := by
  sorry

/-- There is a `3`-uniform hypergraph `G` with `n` vertices whose largest cliques have `n - m`
vertices and have no common vertex. -/
def Unpierced (n m : ℕ) : Prop :=
  ∃ G : Finset (Finset (Fin n)), (∀ e ∈ G, #e = 3) ∧ (∀ S, IsClique G S → #S + m ≤ n) ∧
    (∃ S, IsClique G S ∧ #S + m = n) ∧ ∀ v, ∃ S, IsClique G S ∧ #S + m = n ∧ v ∉ S

/-- **The bound is attained.** For every `m ≥ 1` there is a `3`-uniform hypergraph with
`(m + 2).choose 2` vertices whose largest cliques miss exactly `m` vertices and have no common
vertex. -/
theorem bound_attained {m : ℕ} (hm : 1 ≤ m) : Unpierced ((m + 2).choose 2) m := by
  sorry

/-- **The least defect.** Let `n ≥ 7`. The least `m` for which there is a `3`-uniform hypergraph on
`n` vertices whose largest cliques have `n - m` vertices and no common vertex is the least `m` with
`n ≤ (m + 2).choose 2`. -/
theorem least_defect {n : ℕ} (hn : 7 ≤ n) (m : ℕ) :
    IsLeast {m | Unpierced n m} m ↔ IsLeast {m | n ≤ (m + 2).choose 2} m := by
  sorry

/-- The least `m` with `n ≤ (m + 2).choose 2` differs from `√(2n)` by less than two. -/
theorem least_defect_asymptotic {n m : ℕ} (hn : 2 ≤ n)
    (h : IsLeast {m | n ≤ (m + 2).choose 2} m) :
    (m : ℝ) < √(2 * n) ∧ √(2 * n) < m + 2 := by
  sorry

/-! ## Critical hypergraphs -/

/-- `S` is a transversal (vertex cover, hitting set) of the hypergraph `H`: it has a common element
with every edge. -/
def IsTransversal {α : Type*} (H : Finset (Finset α)) (S : Finset α) : Prop :=
  ∀ e ∈ H, ∃ x ∈ e, x ∈ S

/-- `τ(H) = t`: the hypergraph `H` has a transversal with `t` elements and none with fewer
elements. -/
def TauEq {α : Type*} (H : Finset (Finset α)) (t : ℕ) : Prop :=
  (∃ S, IsTransversal H S ∧ #S = t) ∧ ∀ S, IsTransversal H S → t ≤ #S

/-- The hypergraph `H` is `τ`-critical and `τ(H) = t`: the transversal number of `H` is `t`, and
after the deletion of any edge `e` there is a transversal with fewer than `t` elements. -/
def Critical {α : Type*} [DecidableEq α] (H : Finset (Finset α)) (t : ℕ) : Prop :=
  TauEq H t ∧ ∀ e ∈ H, ∃ S, IsTransversal (H.erase e) S ∧ #S < t

/-- A family of sets is linear if two different members have at most one common element. -/
def Linear {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  ∀ f ∈ F, ∀ g ∈ F, f ≠ g → #(f ∩ g) ≤ 1

/-- **The bound for critical hypergraphs.** A `3`-uniform `τ`-critical hypergraph `H` with
`τ(H) = t` has at most `(t + 2).choose 2` vertices.

The vertices of `H` are the elements of its edges, so `H` has no isolated vertices, and
`H.biUnion id` is the set of all vertices. -/
theorem main {α : Type*} [DecidableEq α] {H : Finset (Finset α)} (h3 : ∀ e ∈ H, #e = 3) {t : ℕ}
    (hc : Critical H t) :
    #(H.biUnion id) ≤ (t + 2).choose 2 := by
  sorry

/-- **The decomposition theorem.** Let `H` be a `3`-uniform `τ`-critical hypergraph. There are a
linear family `F ⊆ H` and a family `𝒦` of pairwise disjoint four-element sets, disjoint from the
members of `F`, such that all triples of every `K ∈ 𝒦` are edges of `H`, and the vertices of `H` are
exactly the elements of the members of `F` and of `𝒦`. -/
theorem decomposition {α : Type*} [DecidableEq α] {H : Finset (Finset α)} (h3 : ∀ e ∈ H, #e = 3)
    {t : ℕ} (hc : Critical H t) :
    ∃ F 𝒦 : Finset (Finset α), F ⊆ H ∧ Linear F ∧
      (∀ K ∈ 𝒦, #K = 4 ∧ ∀ e ⊆ K, #e = 3 → e ∈ H) ∧
      (∀ K ∈ 𝒦, ∀ K' ∈ 𝒦, K ≠ K' → Disjoint K K') ∧
      (∀ K ∈ 𝒦, ∀ f ∈ F, Disjoint K f) ∧
      H.biUnion id = F.biUnion id ∪ 𝒦.biUnion id := by
  sorry

/-! ## Graphs -/

/-- **The graph bound.** Let `G` be a finite simple graph such that for every edge `xy` there is a
set `B` of at most `T - 1` vertices with `x, y ∉ B` that meets every edge different from `xy`.
Then `|E(G)| + |V(G)| ≤ (T + 2).choose 2`, where `V(G)` is the set of non-isolated vertices.

A `τ`-critical graph with transversal number `T` has this property. The converse is not true. -/
theorem graph_bound {α : Type*} [Fintype α] (G : SimpleGraph α) (T : ℕ)
    (h : ∀ x y, G.Adj x y → ∃ B : Finset α, x ∉ B ∧ y ∉ B ∧ #B + 1 ≤ T ∧
      ∀ u v, G.Adj u v → s(u, v) ≠ s(x, y) → u ∈ B ∨ v ∈ B) :
    G.edgeSet.ncard + G.support.ncard ≤ (T + 2).choose 2 := by
  sorry

/-- The graph that consists of `k` disjoint stars with `s` leaves each: `(i, none)` is the centre of
the star with number `i`, and the vertices `(i, some j)` are its leaves. -/
def starForest (k s : ℕ) : SimpleGraph (Fin k × Option (Fin s)) where
  Adj u v := u.1 = v.1 ∧ (u.2 = none ∧ v.2 ≠ none ∨ u.2 ≠ none ∧ v.2 = none)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ h => h.2.elim (fun h => h.2 h.1) fun h => h.1 h.2⟩

open scoped Classical in
/-- **The case of equality in the graph bound.** Let `G` be a finite simple graph such that for every
edge `xy` there is a set `B` of at most `T - 1` vertices with `x, y ∉ B` that meets every edge
different from `xy`, and let `|E(G)| + |V(G)| = (T + 2).choose 2`, where `V(G)` is the set of
non-isolated vertices. Then `G`, without its isolated vertices, is the complete graph with `T + 1`
vertices, or `T = 3` and it is the cycle with five vertices, or it consists of `k` disjoint stars with
`s` leaves each, where `T + 1 = k + s` and `s = k` or `s = k - 1`. -/
theorem graph_extremal {α : Type*} [Fintype α] (G : SimpleGraph α) (T : ℕ)
    (h : ∀ x y, G.Adj x y → ∃ B : Finset α, x ∉ B ∧ y ∉ B ∧ #B + 1 ≤ T ∧
      ∀ u v, G.Adj u v → s(u, v) ≠ s(x, y) → u ∈ B ∨ v ∈ B)
    (hEq : G.edgeSet.ncard + G.support.ncard = (T + 2).choose 2) :
    Nonempty (G.induce G.support ≃g (⊤ : SimpleGraph (Fin (T + 1)))) ∨
      (T = 3 ∧ Nonempty (G.induce G.support ≃g SimpleGraph.cycleGraph 5)) ∨
      ∃ k s, 1 ≤ s ∧ (s = k ∨ s + 1 = k) ∧ T + 1 = k + s ∧
        Nonempty (G.induce G.support ≃g starForest k s) := by
  sorry

/-! ## The cases of equality -/

open scoped Classical in
/-- `H` is isomorphic to `Δ⁺`: there is an injective map `φ` from the vertices and the edges of the
graph `Δ` to the vertices of `H` such that the edges of `H` are the triples
`{φ u, φ v, φ (uv)}`, where `uv` is an edge of `Δ`. -/
def IsPlus {α β : Type*} [DecidableEq α] (H : Finset (Finset α)) (Δ : SimpleGraph β) : Prop :=
  ∃ φ : β ⊕ Δ.edgeSet → α, Function.Injective φ ∧
    ∀ e, e ∈ H ↔ ∃ (u v : β) (h : Δ.Adj u v),
      e = {φ (Sum.inl u), φ (Sum.inl v), φ (Sum.inr ⟨s(u, v), h⟩)}

open scoped Classical in
/-- **The extremal hypergraphs.** Let `H` be a `3`-uniform `τ`-critical hypergraph with `τ(H) = t`
and with exactly `(t + 2).choose 2` vertices (the vertices are the elements of the edges). Then `H` is
isomorphic to `K_{t+1}⁺`, or `t = 2` and `H` is isomorphic to `(2K₂)⁺`, or `t = 3` and `H` is
isomorphic to `C₅⁺`. The graph `starForest 2 1` consists of two disjoint edges. -/
theorem extremal {α : Type*} [DecidableEq α] {H : Finset (Finset α)} (h3 : ∀ e ∈ H, #e = 3) {t : ℕ}
    (hc : Critical H t) (hV : #(H.biUnion id) = (t + 2).choose 2) :
    IsPlus H (⊤ : SimpleGraph (Fin (t + 1))) ∨ (t = 2 ∧ IsPlus H (starForest 2 1)) ∨
      (t = 3 ∧ IsPlus H (SimpleGraph.cycleGraph 5)) := by
  sorry

open scoped Classical in
/-- An `(n, m)`-structure on the finite set `α` with `n` elements: a family `𝒩` of subsets with
`n - m ≥ 3` elements whose union is everything and whose intersection is empty, such that every
proper non-empty subfamily has a common element, and such that every set with more than `n - m`
elements contains a triple that is in no member of `𝒩`. -/
structure IsStructure {α : Type*} [Fintype α] (𝒩 : Finset (Finset α)) (m : ℕ) : Prop where
  three_le : m + 3 ≤ Fintype.card α
  card_eq : ∀ N ∈ 𝒩, #N = Fintype.card α - m
  union : ∀ v, ∃ N ∈ 𝒩, v ∈ N
  inter : ∀ v, ∃ N ∈ 𝒩, v ∉ N
  proper : ∀ 𝒩' ⊂ 𝒩, 𝒩'.Nonempty → ∃ v, ∀ N ∈ 𝒩', v ∈ N
  triple : ∀ S : Finset α, Fintype.card α - m < #S → ∃ e ⊆ S, #e = 3 ∧ ∀ N ∈ 𝒩, ¬ e ⊆ N

open scoped Classical in
/-- **Uniqueness of the extremal structures.** Let `m ≥ 4`, let `α` have `n = (m + 2).choose 2`
elements, and let `𝒩` be an `(n, m)`-structure on `α`. Then the elements of `α` can be named by the
vertices and the edges of the complete graph with `m + 1` vertices in such a way that `𝒩` consists of
the sets `N_{ij} = {i, j} ∪ {all edges different from ij}`. -/
theorem structure_unique {α : Type*} [Fintype α] {𝒩 : Finset (Finset α)} {m : ℕ}
    (hm : 4 ≤ m) (h : IsStructure 𝒩 m) (hn : Fintype.card α = (m + 2).choose 2) :
    ∃ φ : Fin (m + 1) ⊕ (⊤ : SimpleGraph (Fin (m + 1))).edgeSet ≃ α,
      ∀ N, N ∈ 𝒩 ↔ ∃ (i j : Fin (m + 1)) (hij : (⊤ : SimpleGraph (Fin (m + 1))).Adj i j),
        N = {φ (Sum.inl i), φ (Sum.inl j)} ∪
          (univ.erase ⟨s(i, j), hij⟩).image fun e => φ (Sum.inr e) := by
  sorry

/-! ## Convex sets in the plane -/

open scoped Classical in
/-- **Eckhoff's conjecture.** Let `F i`, `i ∈ s`, be a finite family of at least
`(m + 2).choose 2` convex sets in the plane, `m ≥ 1`. If for every `(m + 2).choose 2` members of the
family some point is common to all but at most `m - 1` of them, then some point is common to all but
at most `m - 1` members of the family.

The plane is a real vector space `E` of dimension two. The sets are indexed, so a set may occur
several times in the family. For `m = 1` this is Helly's theorem in the plane. -/
theorem eckhoff {ι E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 2) (F : ι → Set E) (s : Finset ι) (m : ℕ) (hm : 1 ≤ m)
    (hconv : ∀ i ∈ s, Convex ℝ (F i)) (hs : (m + 2).choose 2 ≤ #s)
    (h : ∀ I ⊆ s, #I = (m + 2).choose 2 → ∃ p : E, #(I.filter fun i => p ∉ F i) ≤ m - 1) :
    ∃ p : E, #(s.filter fun i => p ∉ F i) ≤ m - 1 := by
  sorry

end SP
