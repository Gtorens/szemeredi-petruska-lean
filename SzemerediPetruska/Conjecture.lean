module

public import SzemerediPetruska.Main

/-!
# The Szemerédi–Petruska conjecture and Eckhoff's conjecture

`SP.szemeredi_petruska`: the conjecture in its original form, about the largest cliques of a
`3`-uniform hypergraph.

`SP.eckhoff`: the consequence for finite families of convex sets in the plane.
-/

@[expose] public section

namespace SP

open Finset

/-- If every transversal of `H` has at least `m ≥ 1` elements, then `H` contains a `τ`-critical
hypergraph with transversal number `m`. -/
lemma exists_critical {α : Type*} [DecidableEq α] {H : Finset (Finset α)}
    (hne : ∀ e ∈ H, e.Nonempty) {m : ℕ} (hm : 1 ≤ m) (h : ∀ S, IsTransversal H S → m ≤ #S) :
    ∃ H' ⊆ H, Critical H' m := by
  classical
  obtain ⟨H', hH', hmin⟩ := exists_min_image
    (H.powerset.filter fun H' => ∀ S, IsTransversal H' S → m ≤ #S) (fun H' => #H')
    ⟨H, mem_filter.2 ⟨mem_powerset.2 Subset.rfl, h⟩⟩
  obtain ⟨hsub, hH'm⟩ := mem_filter.1 hH'
  have hsub := mem_powerset.1 hsub
  have hdel : ∀ e ∈ H', ∃ S, IsTransversal (H'.erase e) S ∧ #S < m := by
    intro e he
    by_contra hcon
    push Not at hcon
    have h1 := hmin (H'.erase e)
      (mem_filter.2 ⟨mem_powerset.2 ((erase_subset _ _).trans hsub), hcon⟩)
    have h2 := card_erase_add_one he
    omega
  refine ⟨H', hsub, ⟨?_, hH'm⟩, hdel⟩
  obtain ⟨e, he⟩ : H'.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    have := hH'm ∅ (fun e he => absurd he (notMem_empty e))
    rw [card_empty] at this
    omega
  obtain ⟨S, hS, hlt⟩ := hdel e he
  obtain ⟨x, hx⟩ := hne e (hsub he)
  have hT : IsTransversal H' (insert x S) := by
    intro f hf
    by_cases hfe : f = e
    · exact ⟨x, hfe ▸ hx, mem_insert_self _ _⟩
    · obtain ⟨z, hz, hzS⟩ := hS f (mem_erase.2 ⟨hfe, hf⟩)
      exact ⟨z, hz, mem_insert_of_mem hzS⟩
  exact ⟨_, hT, le_antisymm ((card_insert_le _ _).trans hlt) (hH'm _ hT)⟩

/-- `S` is a clique of the `3`-uniform hypergraph `G`: all triples contained in `S` are edges. -/
def IsClique {α : Type*} (G : Finset (Finset α)) (S : Finset α) : Prop :=
  ∀ e ⊆ S, #e = 3 → e ∈ G

/-- **The Szemerédi–Petruska conjecture.** Let `G` be a `3`-uniform hypergraph on a finite vertex
set `α` whose largest cliques have `|α| - m` vertices, `m ≥ 1`, and suppose that no vertex belongs
to all largest cliques. Then `|α| ≤ (m + 2).choose 2`.

Only the three-element members of `G` play a role, so `3`-uniformity need not be assumed. -/
theorem szemeredi_petruska {α : Type*} [Fintype α] (G : Finset (Finset α)) (m : ℕ) (hm : 1 ≤ m)
    (hmax : ∀ S, IsClique G S → #S ≤ Fintype.card α - m)
    (hinter : ∀ v, ∃ S, IsClique G S ∧ #S = Fintype.card α - m ∧ v ∉ S) :
    Fintype.card α ≤ (m + 2).choose 2 := by
  classical
  rcases isEmpty_or_nonempty α with hα | ⟨⟨v₀⟩⟩
  · rw [Fintype.card_eq_zero]; exact Nat.zero_le _
  have hmn : m < Fintype.card α := by
    have : IsClique G {v₀} := by
      intro e he hcard
      have := card_le_card he
      rw [card_singleton] at this
      omega
    have := hmax _ this
    rw [card_singleton] at this
    omega
  let H : Finset (Finset α) := (univ : Finset α).powersetCard 3 \ G
  have memH : ∀ e, e ∈ H ↔ #e = 3 ∧ e ∉ G := by intro e; simp [H]
  have htau : ∀ N, IsTransversal H N → m ≤ #N := by
    intro N hN
    have hcl : IsClique G Nᶜ := by
      intro e he hcard
      by_contra heG
      obtain ⟨x, hx, hxN⟩ := hN e ((memH e).2 ⟨hcard, heG⟩)
      exact (mem_compl.1 (he hx)) hxN
    have h1 := hmax _ hcl
    rw [card_compl] at h1
    have := card_le_univ N
    omega
  obtain ⟨H', hH'H, hc⟩ := exists_critical (H := H)
    (fun e he => card_pos.1 (by rw [((memH e).1 he).1]; norm_num)) hm htau
  have hcov : (univ : Finset α) ⊆ H'.biUnion id := by
    intro v _
    by_contra hv
    obtain ⟨S, hS, hScard, hvS⟩ := hinter v
    have hT : IsTransversal H' (Sᶜ.erase v) := by
      intro e he
      obtain ⟨hcard, heG⟩ := (memH e).1 (hH'H he)
      have : ∃ x ∈ e, x ∉ S := by
        by_contra hcon
        push Not at hcon
        exact heG (hS e hcon hcard)
      obtain ⟨x, hx, hxS⟩ := this
      refine ⟨x, hx, mem_erase.2 ⟨?_, mem_compl.2 hxS⟩⟩
      rintro rfl
      exact hv (mem_biUnion.2 ⟨e, he, hx⟩)
    have h1 := hc.1.2 _ hT
    have h2 := card_erase_add_one (mem_compl.2 hvS)
    rw [card_compl] at h2
    omega
  have h1 := card_le_card hcov
  rw [card_univ] at h1
  exact h1.trans (main (fun e he => ((memH e).1 (hH'H he)).1) hc)

open scoped Classical in
/-- **Eckhoff's conjecture.** Let `F i`, `i ∈ s`, be a finite family of at least
`(m + 2).choose 2` convex sets in the plane, `m ≥ 1`. If for every `(m + 2).choose 2` members of the
family some point is common to all but at most `m - 1` of them, then some point is common to all but
at most `m - 1` members of the family. -/
theorem eckhoff {ι E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 2) (F : ι → Set E) (s : Finset ι) (m : ℕ) (hm : 1 ≤ m)
    (hconv : ∀ i ∈ s, Convex ℝ (F i)) (hs : (m + 2).choose 2 ≤ #s)
    (h : ∀ I ⊆ s, #I = (m + 2).choose 2 → ∃ p : E, #(I.filter fun i => p ∉ F i) ≤ m - 1) :
    ∃ p : E, #(s.filter fun i => p ∉ F i) ≤ m - 1 := by
  let H : Finset (Finset ι) := (s.powersetCard 3).filter fun e => ¬ (⋂ i ∈ e, F i).Nonempty
  have memH : ∀ e, e ∈ H ↔ (e ⊆ s ∧ #e = 3) ∧ ¬ (⋂ i ∈ e, F i).Nonempty := by
    intro e; simp only [H, mem_filter, mem_powersetCard]
  by_cases htr : ∃ D, IsTransversal H D ∧ #D ≤ m - 1
  · obtain ⟨D, hD, hDcard⟩ := htr
    have hcard : 3 ≤ #(s \ D) := by
      have h1 := le_card_sdiff D s
      have h2 := choose_two_mul m
      have h4 : 2 * (m + 2) ≤ (m + 2) * (m + 1) := by nlinarith
      omega
    obtain ⟨p, hp⟩ := Convex.helly_theorem (𝕜 := ℝ) (F := F) (s := s \ D) (by rw [hE]; exact hcard)
      (fun i hi => hconv i (mem_sdiff.1 hi).1) (by
        intro I hI hIcard
        rw [hE] at hIcard
        by_contra hemp
        obtain ⟨x, hx, hxD⟩ := hD I ((memH I).2 ⟨⟨hI.trans sdiff_subset, hIcard⟩, hemp⟩)
        exact (mem_sdiff.1 (hI hx)).2 hxD)
    refine ⟨p, (card_le_card ?_).trans hDcard⟩
    intro i hi
    obtain ⟨his, hip⟩ := mem_filter.1 hi
    by_contra hiD
    exact hip (Set.mem_iInter₂.1 hp i (mem_sdiff.2 ⟨his, hiD⟩))
  · exfalso
    push Not at htr
    obtain ⟨H', hH'H, hc⟩ := exists_critical (H := H)
      (fun e he => card_pos.1 (by rw [((memH e).1 he).1.2]; norm_num)) hm
      (fun D hD => by have := htr D hD; omega)
    have hb := main (fun e he => ((memH e).1 (hH'H he)).1.2) hc
    obtain ⟨I, hI1, hI2, hIcard⟩ := exists_subsuperset_card_eq
      (biUnion_subset.2 fun e he => ((memH e).1 (hH'H he)).1.1 : H'.biUnion id ⊆ s) hb hs
    obtain ⟨p, hp⟩ := h I hI2 hIcard
    have hT : IsTransversal H' (I.filter fun i => p ∉ F i) := by
      intro e he
      by_contra hcon
      push Not at hcon
      refine ((memH e).1 (hH'H he)).2 ⟨p, Set.mem_iInter₂.2 fun i hi => ?_⟩
      by_contra hip
      exact hcon i hi (mem_filter.2 ⟨hI1 (mem_biUnion.2 ⟨e, he, hi⟩), hip⟩)
    have := hc.1.2 _ hT
    omega

end SP
