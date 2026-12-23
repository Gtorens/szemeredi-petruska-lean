module

public import SzemerediPetruska.Structures

/-!
# The hypotheses can be satisfied

Small examples show that the main theorems are not vacuous.

* Three vertices, no edges and `m = 1` satisfy the hypotheses of `SP.szemeredi_petruska`, with
  equality in the bound.
* The four triples of a four-element set form a `τ`-critical hypergraph with transversal number `2`.
* For `m = 2` the three sets `N_{ij}` of `SP.structure_unique` form a `(6, 2)`-structure on the set
  `{0, …, 5}`, where `3, 4, 5` are the names of the edges `01, 02, 12`. This shows that the conditions
  of `SP.IsStructure` can be satisfied (the theorem itself needs `m ≥ 4`).
-/

public section

example : (∀ S, SP.IsClique (∅ : Finset (Finset (Fin 3))) S → S.card ≤ Fintype.card (Fin 3) - 1) ∧
    (∀ v, ∃ S, SP.IsClique (∅ : Finset (Finset (Fin 3))) S ∧
      S.card = Fintype.card (Fin 3) - 1 ∧ v ∉ S) ∧
    Fintype.card (Fin 3) = (1 + 2).choose 2 := by
  unfold SP.IsClique
  decide

instance (H : Finset (Finset (Fin 4))) (S : Finset (Fin 4)) : Decidable (SP.IsTransversal H S) := by
  unfold SP.IsTransversal; infer_instance

example : SP.Critical ((Finset.univ : Finset (Fin 4)).powersetCard 3) 2 := by
  unfold SP.Critical SP.TauEq
  decide

example : SP.IsStructure ({{0, 1, 4, 5}, {0, 2, 3, 5}, {1, 2, 3, 4}} : Finset (Finset (Fin 6))) 2 where
  three_le := by decide
  card_eq := by decide
  union := by decide
  inter := by decide
  proper := by
    intro 𝒩' h _
    obtain ⟨N, hN, hN'⟩ := Finset.exists_of_ssubset h
    have key : ∀ M ∈ 𝒩', M ≠ N ∧ (M = {0, 1, 4, 5} ∨ M = {0, 2, 3, 5} ∨ M = {1, 2, 3, 4}) :=
      fun M hM => ⟨fun h' => hN' (h' ▸ hM), by simpa using h.1 hM⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hN
    rcases hN with rfl | rfl | rfl
    · refine ⟨2, fun M hM => ?_⟩
      obtain ⟨h1, rfl | rfl | rfl⟩ := key M hM
      exacts [absurd rfl h1, by decide, by decide]
    · refine ⟨1, fun M hM => ?_⟩
      obtain ⟨h1, rfl | rfl | rfl⟩ := key M hM
      exacts [by decide, absurd rfl h1, by decide]
    · refine ⟨0, fun M hM => ?_⟩
      obtain ⟨h1, rfl | rfl | rfl⟩ := key M hM
      exacts [by decide, by decide, absurd rfl h1]
  triple := by
    have key : ∀ S : Finset (Fin 6), 4 < S.card → ∃ e ∈ S.powersetCard 3,
        ∀ N ∈ ({{0, 1, 4, 5}, {0, 2, 3, 5}, {1, 2, 3, 4}} : Finset (Finset (Fin 6))), ¬ e ⊆ N := by
      decide +kernel
    intro S hS
    obtain ⟨e, he, h⟩ := key S hS
    exact ⟨e, (Finset.mem_powersetCard.1 he).1, (Finset.mem_powersetCard.1 he).2, h⟩
