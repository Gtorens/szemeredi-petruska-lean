module

public import SzemerediPetruska.Conjecture
public import SzemerediPetruska.Extremal

/-!
# Uniqueness of the extremal structures

`SP.structure_unique`: for `m ≥ 4` and `n = (m + 2).choose 2` there is, up to the names of the
elements, only one `(n, m)`-structure in the sense of Jobson, Kézdy, Pervenecki and Lehel.
-/

@[expose] public section

namespace SP

open Finset
open scoped Classical

variable {α : Type*} [Fintype α]

/-- An `(n, m)`-structure on the finite set `α` with `n` elements: a family `𝒩` of subsets with
`n - m ≥ 3` elements whose union is everything and whose intersection is empty, such that every
proper non-empty subfamily has a common element, and such that every set with more than `n - m`
elements contains a triple that is in no member of `𝒩`. -/
structure IsStructure (𝒩 : Finset (Finset α)) (m : ℕ) : Prop where
  three_le : m + 3 ≤ Fintype.card α
  card_eq : ∀ N ∈ 𝒩, #N = Fintype.card α - m
  union : ∀ v, ∃ N ∈ 𝒩, v ∈ N
  inter : ∀ v, ∃ N ∈ 𝒩, v ∉ N
  proper : ∀ 𝒩' ⊂ 𝒩, 𝒩'.Nonempty → ∃ v, ∀ N ∈ 𝒩', v ∈ N
  triple : ∀ S : Finset α, Fintype.card α - m < #S → ∃ e ⊆ S, #e = 3 ∧ ∀ N ∈ 𝒩, ¬ e ⊆ N

/-- The triples of an `(n, m)`-structure that are in no member contain a critical hypergraph that
covers all elements, and the complements of the members are transversals of it. -/
lemma IsStructure.critical {𝒩 : Finset (Finset α)} {m : ℕ} (h : IsStructure 𝒩 m) (hm : 1 ≤ m) :
    ∃ H : Finset (Finset α), (∀ e ∈ H, #e = 3) ∧ Critical H m ∧ H.biUnion id = univ ∧
      ∀ N ∈ 𝒩, IsTransversal H Nᶜ := by
  let H : Finset (Finset α) := (univ.powersetCard 3).filter fun e => ∀ N ∈ 𝒩, ¬ e ⊆ N
  have memH : ∀ e, e ∈ H ↔ #e = 3 ∧ ∀ N ∈ 𝒩, ¬ e ⊆ N := by intro e; simp [H]
  have h3 := h.three_le
  obtain ⟨H', hH'H, hc⟩ := exists_critical (H := H)
    (fun e he => card_pos.1 (by rw [((memH e).1 he).1]; norm_num)) hm (by
    intro S hS
    by_contra hlt
    have h1 := card_compl S
    obtain ⟨e, heS, he3, heN⟩ := h.triple Sᶜ (by omega)
    obtain ⟨x, hx, hxS⟩ := hS e ((memH e).2 ⟨he3, heN⟩)
    exact mem_compl.1 (heS hx) hxS)
  have htr : ∀ N ∈ 𝒩, IsTransversal H' Nᶜ := by
    intro N hN e he
    obtain ⟨x, hx, hxN⟩ := not_subset.1 (((memH e).1 (hH'H he)).2 N hN)
    exact ⟨x, hx, mem_compl.2 hxN⟩
  refine ⟨H', fun e he => ((memH e).1 (hH'H he)).1, hc, eq_univ_iff_forall.2 fun v => ?_, htr⟩
  by_contra hv
  obtain ⟨N, hN, hvN⟩ := h.inter v
  have h1 := hc.1.2 (Nᶜ.erase v) (by
    intro e he
    obtain ⟨x, hx, hxN⟩ := htr N hN e he
    refine ⟨x, hx, mem_erase.2 ⟨?_, hxN⟩⟩
    rintro rfl
    exact hv (mem_biUnion.2 ⟨e, he, hx⟩))
  have h2 := card_erase_add_one (mem_compl.2 hvN)
  have h4 := card_compl N
  have h5 := h.card_eq N hN
  omega

/-- A set of `m` vertices and edges of `K_{m+1}` that contains, for every edge, one of its ends or
the edge itself, and that contains the edge `ij`, consists of `ij` and of all vertices except `i`
and `j`. -/
lemma cover_with_edge {m : ℕ} {A : Finset (Fin (m + 1))}
    {B : Finset (⊤ : SimpleGraph (Fin (m + 1))).edgeSet}
    (hcov : ∀ u v (h : (⊤ : SimpleGraph (Fin (m + 1))).Adj u v),
      u ∈ A ∨ v ∈ A ∨ (⟨s(u, v), h⟩ : (⊤ : SimpleGraph (Fin (m + 1))).edgeSet) ∈ B)
    (hcard : #A + #B = m) {i j : Fin (m + 1)} (hij : (⊤ : SimpleGraph (Fin (m + 1))).Adj i j)
    (he : ⟨s(i, j), hij⟩ ∈ B) : (∀ u, u ∉ A ↔ u = i ∨ u = j) ∧ B = {⟨s(i, j), hij⟩} := by
  have hA := card_compl A
  rw [Fintype.card_fin] at hA
  have hAle := card_le_univ A
  rw [Fintype.card_fin] at hAle
  -- all edges in `B` contain every vertex outside `A`
  have key : ∀ u, u ∉ A → ∀ e ∈ B, u ∈ e.1 := by
    intro u hu e he
    let g : Fin (m + 1) → (⊤ : SimpleGraph (Fin (m + 1))).edgeSet := fun v =>
      if h : (⊤ : SimpleGraph (Fin (m + 1))).Adj u v then ⟨s(u, v), h⟩ else e
    have hg : ∀ v ∈ Aᶜ.erase u, ∃ h, g v = ⟨s(u, v), h⟩ := by
      intro v hv
      have h : (⊤ : SimpleGraph (Fin (m + 1))).Adj u v := (ne_of_mem_erase hv).symm
      exact ⟨h, dite_eq_left h⟩
    have h1 : (Aᶜ.erase u).image g ⊆ B := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
      obtain ⟨h, hgv⟩ := hg v hv
      rw [hgv]
      rcases hcov u v h with h2 | h2 | h2
      · exact absurd h2 hu
      · exact absurd h2 (mem_compl.1 (mem_of_mem_erase hv))
      · exact h2
    have h2 : #((Aᶜ.erase u).image g) = #(Aᶜ.erase u) := by
      refine card_image_of_injOn fun v hv w hw hvw => ?_
      obtain ⟨h, hgv⟩ := hg v hv
      obtain ⟨h', hgw⟩ := hg w hw
      have hvw : g v = g w := hvw
      rw [hgv, hgw, Subtype.mk.injEq] at hvw
      exact Sym2.congr_right.1 hvw
    have h3 := card_erase_add_one (mem_compl.2 hu)
    have h4 := eq_of_subset_of_card_le h1 (by omega)
    rw [← h4] at he
    obtain ⟨v, hv, hve⟩ := mem_image.1 he
    obtain ⟨h, hgv⟩ := hg v hv
    rw [← hve, hgv]
    exact Sym2.mem_mk_left _ _
  have h1 : Aᶜ ⊆ {i, j} := by
    intro u hu
    have := key u (mem_compl.1 hu) _ he
    rw [mem_insert, mem_singleton]
    exact Sym2.mem_iff.1 this
  have h2 : #({i, j} : Finset (Fin (m + 1))) = 2 := card_pair hij.ne
  have h3 : 0 < #B := card_pos.2 ⟨_, he⟩
  have h4 := card_le_card h1
  have h5 := eq_of_subset_of_card_le h1 (by omega)
  refine ⟨fun u => ?_, ?_⟩
  · rw [← mem_compl, h5, mem_insert, mem_singleton]
  · obtain ⟨x, hx⟩ := card_eq_one.1 (by omega : #B = 1)
    rw [hx] at he ⊢
    rw [mem_singleton.1 he]

/-- **Uniqueness of the extremal structures.** Let `m ≥ 4`, let `α` have `n = (m + 2).choose 2`
elements, and let `𝒩` be an `(n, m)`-structure on `α`. Then the elements of `α` can be named by the
vertices and the edges of the complete graph with `m + 1` vertices in such a way that `𝒩` consists of
the sets `N_{ij} = {i, j} ∪ {all edges different from ij}`. -/
theorem structure_unique {𝒩 : Finset (Finset α)} {m : ℕ} (hm : 4 ≤ m) (h : IsStructure 𝒩 m)
    (hn : Fintype.card α = (m + 2).choose 2) :
    ∃ φ : Fin (m + 1) ⊕ (⊤ : SimpleGraph (Fin (m + 1))).edgeSet ≃ α,
      ∀ N, N ∈ 𝒩 ↔ ∃ (i j : Fin (m + 1)) (hij : (⊤ : SimpleGraph (Fin (m + 1))).Adj i j),
        N = {φ (Sum.inl i), φ (Sum.inl j)} ∪
          (univ.erase ⟨s(i, j), hij⟩).image fun e => φ (Sum.inr e) := by
  obtain ⟨H, h3, hc, hcov, htr⟩ := h.critical (by omega)
  obtain ⟨φ, hφ, hH⟩ : IsPlus H (⊤ : SimpleGraph (Fin (m + 1))) := by
    rcases extremal h3 hc (by rw [hcov, card_univ, hn]) with h1 | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1
    · omega
    · omega
  have hsurj : Function.Surjective φ := by
    intro v
    obtain ⟨e, he, hv⟩ := mem_biUnion.1 (hcov ▸ mem_univ v)
    obtain ⟨i, j, hij, rfl⟩ := (hH e).1 he
    simp only [id, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  let ψ := Equiv.ofBijective φ ⟨hφ, hsurj⟩
  -- a member that misses the edge `ij` is `N_{ij}`
  have key : ∀ N ∈ 𝒩, ∀ i j (hij : (⊤ : SimpleGraph (Fin (m + 1))).Adj i j),
      φ (Sum.inr ⟨s(i, j), hij⟩) ∉ N → N = {φ (Sum.inl i), φ (Sum.inl j)} ∪
        (univ.erase ⟨s(i, j), hij⟩).image fun e => φ (Sum.inr e) := by
    intro N hN i j hij hNe
    let A : Finset (Fin (m + 1)) := univ.filter fun u => φ (Sum.inl u) ∉ N
    let B : Finset (⊤ : SimpleGraph (Fin (m + 1))).edgeSet := univ.filter fun e => φ (Sum.inr e) ∉ N
    have hcard : #A + #B = m := by
      have h1 : Nᶜ = (A.disjSum B).map ψ.toEmbedding := by
        ext v
        obtain ⟨x, rfl⟩ := hsurj v
        rw [mem_compl, mem_map_equiv, show ψ.symm (φ x) = x from ψ.symm_apply_apply x]
        rcases x with u | e
        · simp [A]
        · simp [B]
      have h2 := congrArg card h1
      rw [card_map, card_disjSum, card_compl, h.card_eq N hN] at h2
      have := h.three_le
      omega
    obtain ⟨h1, h2⟩ := cover_with_edge (A := A) (B := B) (by
      intro u v huv
      obtain ⟨x, hx, hxN⟩ := htr N hN _ ((hH _).2 ⟨u, v, huv, rfl⟩)
      have hxN := mem_compl.1 hxN
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inl (mem_filter.2 ⟨mem_univ _, hxN⟩)
      · exact Or.inr (Or.inl (mem_filter.2 ⟨mem_univ _, hxN⟩))
      · exact Or.inr (Or.inr (mem_filter.2 ⟨mem_univ _, hxN⟩))) hcard hij
      (mem_filter.2 ⟨mem_univ _, hNe⟩)
    ext v
    obtain ⟨x, rfl⟩ := hsurj v
    rcases x with u | e
    · have := h1 u
      simp only [A, mem_filter, mem_univ, true_and, not_not] at this
      simp [this, hφ.eq_iff]
    · have : e ∈ B ↔ e = ⟨s(i, j), hij⟩ := by rw [h2, mem_singleton]
      simp only [B, mem_filter, mem_univ, true_and] at this
      rw [← not_iff_not, this]
      simp [hφ.eq_iff]
  have all : ∀ i j (hij : (⊤ : SimpleGraph (Fin (m + 1))).Adj i j),
      {φ (Sum.inl i), φ (Sum.inl j)} ∪
        (univ.erase ⟨s(i, j), hij⟩).image (fun e => φ (Sum.inr e)) ∈ 𝒩 := by
    intro i j hij
    obtain ⟨N, hN, hv⟩ := h.inter (φ (Sum.inr ⟨s(i, j), hij⟩))
    exact key N hN i j hij hv ▸ hN
  refine ⟨ψ, fun N => ⟨fun hN => ?_, ?_⟩⟩
  · by_contra hcon
    let 𝒩' := 𝒩.filter fun N => ∃ (i j : Fin (m + 1))
      (hij : (⊤ : SimpleGraph (Fin (m + 1))).Adj i j), N = {φ (Sum.inl i), φ (Sum.inl j)} ∪
        (univ.erase ⟨s(i, j), hij⟩).image fun e => φ (Sum.inr e)
    have hmem : ∀ i j (hij : (⊤ : SimpleGraph (Fin (m + 1))).Adj i j),
        {φ (Sum.inl i), φ (Sum.inl j)} ∪
          (univ.erase ⟨s(i, j), hij⟩).image (fun e => φ (Sum.inr e)) ∈ 𝒩' :=
      fun i j hij => mem_filter.2 ⟨all i j hij, i, j, hij, rfl⟩
    have pick : ∀ u : Fin (m + 1), ∃ i j : Fin (m + 1), i ≠ j ∧ u ≠ i ∧ u ≠ j := by
      intro u
      have h1 : 1 < #((univ : Finset (Fin (m + 1))).erase u) := by
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
      obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 h1
      exact ⟨i, j, hij, (ne_of_mem_erase hi).symm, (ne_of_mem_erase hj).symm⟩
    obtain ⟨v, hv⟩ := h.proper 𝒩' (filter_ssubset.2 ⟨N, hN, hcon⟩) (by
      obtain ⟨i, j, hij, -, -⟩ := pick 0
      exact ⟨_, hmem i j hij⟩)
    obtain ⟨x, rfl⟩ := hsurj v
    rcases x with u | ⟨e, he⟩
    · obtain ⟨i, j, hij, h1, h2⟩ := pick u
      have := hv _ (hmem i j hij)
      simp [hφ.eq_iff, h1, h2] at this
    · induction e using Sym2.ind with
      | _ i j =>
        have := hv _ (hmem i j he)
        simp [hφ.eq_iff] at this
  · rintro ⟨i, j, hij, rfl⟩
    exact all i j hij

end SP
