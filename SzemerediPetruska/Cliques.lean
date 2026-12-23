module

public import SzemerediPetruska.Conjecture

/-!
# The vertices that belong to all largest cliques

`SP.card_common_ge`: if the largest cliques of a `3`-uniform hypergraph on `n` vertices have `n - m`
vertices, `m ≥ 1`, then at least `n - (m + 2).choose 2` vertices belong to all of them.
-/

@[expose] public section

namespace SP

open Finset
open scoped Classical

/-- **The common part of the largest cliques.** Let `G` be a `3`-uniform hypergraph on a finite vertex
set `α` whose largest cliques have `|α| - m` vertices, `m ≥ 1`. Then at least
`|α| - (m + 2).choose 2` vertices belong to all largest cliques.

Only the three-element members of `G` play a role, so `3`-uniformity need not be assumed. -/
theorem card_common_ge {α : Type*} [Fintype α] (G : Finset (Finset α)) (m : ℕ) (hm : 1 ≤ m)
    (hmax : ∀ S, IsClique G S → #S ≤ Fintype.card α - m) :
    Fintype.card α - (m + 2).choose 2 ≤
      #(univ.filter fun v => ∀ S, IsClique G S → #S = Fintype.card α - m → v ∈ S) := by
  rcases isEmpty_or_nonempty α with hα | ⟨⟨v₀⟩⟩
  · rw [Fintype.card_eq_zero, Nat.zero_sub]; exact Nat.zero_le _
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
  have hcov : (univ.filter fun v => ∀ S, IsClique G S → #S = Fintype.card α - m → v ∈ S)ᶜ ⊆
      H'.biUnion id := by
    intro v hv
    simp only [mem_compl, mem_filter, mem_univ, true_and] at hv
    push Not at hv
    obtain ⟨S, hS, hScard, hvS⟩ := hv
    by_contra hv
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
  have h1 := (card_le_card hcov).trans (main (fun e he => ((memH e).1 (hH'H he)).1) hc)
  rw [card_compl] at h1
  omega

end SP
