module

public import SzemerediPetruska.Cliques

/-!
# The least defect for a given number of vertices

`SP.bound_attained`: the bound of the Szemerédi–Petruska conjecture is attained for every `m ≥ 1`.

`SP.least_defect`: for `n ≥ 7` the least `m` for which there is a `3`-uniform hypergraph on `n`
vertices whose largest cliques have `n - m` vertices and no common vertex is the least `m` with
`n ≤ (m + 2).choose 2`.
-/

@[expose] public section

namespace SP

open Finset
open scoped Classical

/-- There is a `3`-uniform hypergraph `G` with `n` vertices whose largest cliques have `n - m`
vertices and have no common vertex. -/
def Unpierced (n m : ℕ) : Prop :=
  ∃ G : Finset (Finset (Fin n)), (∀ e ∈ G, #e = 3) ∧ (∀ S, IsClique G S → #S + m ≤ n) ∧
    (∃ S, IsClique G S ∧ #S + m = n) ∧ ∀ v, ∃ S, IsClique G S ∧ #S + m = n ∧ v ∉ S

/-! ### Proper edge colourings of complete graphs with a given number of colours -/

/-- The edges of the complete graph on `Fin k`. -/
def edges (k : ℕ) : Finset (Sym2 (Fin k)) := univ.filter fun e => ¬ e.IsDiag

/-- `col` is a proper edge colouring of the complete graph on `Fin k` with exactly `c` colours. -/
def Colouring (k c : ℕ) (col : Sym2 (Fin k) → ℕ) : Prop :=
  (∀ i j j', j ≠ i → j' ≠ i → col s(i, j) = col s(i, j') → j = j') ∧ #((edges k).image col) = c

lemma mem_edges {k : ℕ} {i j : Fin k} : s(i, j) ∈ edges k ↔ i ≠ j := by
  simp [edges]

lemma card_edges (k : ℕ) : #(edges k) = k.choose 2 := by
  have := Sym2.card_subtype_not_diag (α := Fin k)
  rw [Fintype.card_fin, Fintype.card_subtype] at this
  exact this

/-- One colour more: an edge that shares its colour with another edge gets a new colour. -/
lemma Colouring.succ {k c : ℕ} {col : Sym2 (Fin k) → ℕ} (h : Colouring k c col)
    (hc : c < k.choose 2) : ∃ col', Colouring k (c + 1) col' := by
  obtain ⟨e, he, e', he', hne, hcol⟩ : ∃ e ∈ edges k, ∃ e' ∈ edges k, e ≠ e' ∧ col e = col e' := by
    refine exists_ne_map_eq_of_card_lt_of_maps_to (t := (edges k).image col) ?_
      fun e he => mem_image_of_mem _ he
    rw [h.2, card_edges]; exact hc
  obtain ⟨N, hN⟩ := Infinite.exists_notMem_finset (univ.image col)
  have hN : ∀ x, col x ≠ N := fun x hx => hN (hx ▸ mem_image_of_mem _ (mem_univ _))
  refine ⟨Function.update col e N, ?_, ?_⟩
  · intro i j j' hj hj' hjj
    by_cases h1 : s(i, j) = e <;> by_cases h2 : s(i, j') = e
    · exact Sym2.congr_right.1 (h1.trans h2.symm)
    · rw [h1, Function.update_self, Function.update_of_ne h2] at hjj
      exact absurd hjj.symm (hN _)
    · rw [h2, Function.update_self, Function.update_of_ne h1] at hjj
      exact absurd hjj (hN _)
    · rw [Function.update_of_ne h1, Function.update_of_ne h2] at hjj
      exact h.1 i j j' hj hj' hjj
  · have h1 : (edges k).image (Function.update col e N) = insert N ((edges k).image col) := by
      ext x
      simp only [mem_image, mem_insert]
      constructor
      · rintro ⟨f, hf, rfl⟩
        by_cases hfe : f = e
        · left; rw [hfe, Function.update_self]
        · right; exact ⟨f, hf, by rw [Function.update_of_ne hfe]⟩
      · rintro (rfl | ⟨f, hf, rfl⟩)
        · exact ⟨e, he, Function.update_self _ _ _⟩
        · by_cases hfe : f = e
          · exact ⟨e', he', by rw [Function.update_of_ne hne.symm, hfe, hcol]⟩
          · exact ⟨f, hf, Function.update_of_ne hfe _ _⟩
    rw [h1, card_insert_of_notMem, h.2]
    intro hx
    obtain ⟨f, -, hf⟩ := mem_image.1 hx
    exact hN f hf

/-- All larger numbers of colours are possible, up to the number of edges. -/
lemma Colouring.mono {k c c' : ℕ} (h : ∃ col, Colouring k c col) (hcc : c ≤ c')
    (hc' : c' ≤ k.choose 2) : ∃ col, Colouring k c' col := by
  induction c', hcc using Nat.le_induction with
  | base => exact h
  | succ d hd ih =>
    obtain ⟨col, hcol⟩ := ih (by omega)
    exact hcol.succ (by omega)

/-- The complete graph with `m + 1 ≥ 4` vertices has a proper edge colouring with exactly
`m.choose 2` colours. -/
lemma colouring_base {m : ℕ} (hm : 3 ≤ m) : ∃ col, Colouring (m + 1) (m.choose 2) col := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hm
  · refine ⟨Sym2.lift ⟨fun i j => i.val ^^^ j.val, fun i j => Nat.xor_comm _ _⟩, ?_, ?_⟩
    · decide
    · decide
  · let col : Sym2 (Fin (m + 1)) → ℕ :=
      Sym2.lift ⟨fun i j => (i + j).val, fun i j => congrArg Fin.val (add_comm i j)⟩
    have h1 : Colouring (m + 1) #((edges (m + 1)).image col) col := by
      refine ⟨fun i j j' _ _ h => ?_, rfl⟩
      exact add_left_cancel (Fin.val_injective h)
    have h2 : #((edges (m + 1)).image col) ≤ m + 1 := by
      refine (card_le_card (t := range (m + 1)) ?_).trans (card_range _).le
      intro x hx
      obtain ⟨e, -, rfl⟩ := mem_image.1 hx
      induction e using Sym2.ind with
      | _ i j => exact mem_range.2 (i + j).2
    have h3 : m + 1 ≤ m.choose 2 := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
      have := choose_two_mul (r + 2)
      have h4 : r + 2 + 2 = Nat.succ 3 + r := by omega
      rw [h4] at this
      nlinarith
    exact Colouring.mono ⟨col, h1⟩ (h2.trans h3) (Nat.choose_le_choose 2 (by omega))

/-! ### The construction -/

/-- The vertices `1, …, m + 1` and the colours of a proper edge colouring of the complete graph on
them carry a hypergraph whose largest cliques miss exactly `m` vertices and have no common vertex: its
edges are the triples different from all `{i, j, colour of ij}`. -/
lemma Colouring.unpierced {m c : ℕ} (hm : 1 ≤ m) {col : Sym2 (Fin (m + 1)) → ℕ}
    (h : Colouring (m + 1) c col) : Unpierced (m + 1 + c) m := by
  obtain ⟨hprop, hcard⟩ := h
  -- the vertices `a i` and the colours `b k`
  let C := (edges (m + 1)).image col
  let ε : C ≃ Fin c := C.equivFinOfCardEq hcard
  let φ : Fin (m + 1) ⊕ C ≃ Fin (m + 1 + c) :=
    (Equiv.sumCongr (Equiv.refl _) ε).trans finSumFinEquiv
  have hinj : Function.Injective fun i => φ (Sum.inl i) := φ.injective.comp Sum.inl_injective
  have hC : ∀ {i j : Fin (m + 1)}, i ≠ j → col s(i, j) ∈ C :=
    fun hij => mem_image_of_mem _ (mem_edges.2 hij)
  let H : Finset (Finset (Fin (m + 1 + c))) := univ.filter fun e =>
    ∃ (i j : Fin (m + 1)) (hij : i ≠ j),
      e = {φ (Sum.inl i), φ (Sum.inl j), φ (Sum.inr ⟨col s(i, j), hC hij⟩)}
  have hH : ∀ {i j : Fin (m + 1)} (hij : i ≠ j),
      {φ (Sum.inl i), φ (Sum.inl j), φ (Sum.inr ⟨col s(i, j), hC hij⟩)} ∈ H :=
    fun {i j} hij => mem_filter.2 ⟨mem_univ _, i, j, hij, rfl⟩
  have hH3 : ∀ e ∈ H, #e = 3 := by
    intro e he
    obtain ⟨-, i, j, hij, rfl⟩ := mem_filter.1 he
    rw [card_eq_three]
    exact ⟨_, _, _, by simp [hij], by simp, by simp, rfl⟩
  -- every transversal has at least `m` elements
  have htau : ∀ S, IsTransversal H S → m ≤ #S := by
    intro S hS
    by_cases hU : ∀ i, φ (Sum.inl i) ∈ S
    · have h3 : #(univ.image fun i : Fin (m + 1) => φ (Sum.inl i)) ≤ #S :=
        card_le_card (image_subset_iff.2 fun i _ => hU i)
      rw [card_image_of_injective _ hinj, card_univ,
        Fintype.card_fin] at h3
      omega
    · push Not at hU
      obtain ⟨u, hu⟩ := hU
      let g : Fin (m + 1) → Fin (m + 1 + c) := fun i =>
        if φ (Sum.inl i) ∈ S then φ (Sum.inl i) else
          if hi : u ≠ i then φ (Sum.inr ⟨col s(u, i), hC hi⟩) else φ (Sum.inl i)
      have h3 : #((univ : Finset (Fin (m + 1))).erase u) ≤ #S := by
        refine card_le_card_of_injOn g ?_ ?_
        · intro i hi
          have hi : u ≠ i := (ne_of_mem_erase (mem_coe.1 hi)).symm
          by_cases hiS : φ (Sum.inl i) ∈ S
          · simp [g, hiS]
          · obtain ⟨x, hx, hxS⟩ := hS _ (hH hi)
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact absurd hxS hu
            · exact absurd hxS hiS
            · simpa [g, hiS, hi] using hxS
        · intro i hi j hj hij
          have hi : u ≠ i := (ne_of_mem_erase (mem_coe.1 hi)).symm
          have hj : u ≠ j := (ne_of_mem_erase (mem_coe.1 hj)).symm
          by_cases hiS : φ (Sum.inl i) ∈ S <;> by_cases hjS : φ (Sum.inl j) ∈ S <;>
            simp only [g, hiS, hjS, hi, hj, ite_true, ite_false, dite_true, ne_eq, not_false_eq_true,
              φ.injective.eq_iff, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq]
              at hij
          · exact hij
          · exact hprop u i j hi.symm hj.symm hij
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h3
      omega
  -- every vertex is in a transversal with `m` elements
  have hmin : ∀ v, ∃ S, IsTransversal H S ∧ #S = m ∧ v ∈ S := by
    intro v
    obtain ⟨x, rfl⟩ := φ.surjective v
    rcases x with u | ⟨k, hk⟩
    · obtain ⟨i, hi⟩ : ∃ i : Fin (m + 1), i ≠ u := by
        have : Nontrivial (Fin (m + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
        exact exists_ne u
      refine ⟨(univ.erase i).image fun j => φ (Sum.inl j), ?_, ?_, ?_⟩
      · intro e he
        obtain ⟨-, a, b, hab, rfl⟩ := mem_filter.1 he
        by_cases hai : a = i
        · exact ⟨φ (Sum.inl b), by simp, mem_image_of_mem _
            (mem_erase.2 ⟨fun h => hab (hai.trans h.symm), mem_univ _⟩)⟩
        · exact ⟨φ (Sum.inl a), by simp, mem_image_of_mem _ (mem_erase.2 ⟨hai, mem_univ _⟩)⟩
      · rw [card_image_of_injective _ hinj,
          card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
        omega
      · exact mem_image_of_mem _ (mem_erase.2 ⟨hi.symm, mem_univ _⟩)
    · obtain ⟨e, he, hek⟩ := mem_image.1 hk
      induction e using Sym2.ind with
      | _ i j =>
        have hij := mem_edges.1 he
        subst hek
        refine ⟨insert (φ (Sum.inr ⟨col s(i, j), hk⟩))
          (((univ.erase i).erase j).image fun j => φ (Sum.inl j)), ?_, ?_, mem_insert_self _ _⟩
        · intro e he
          obtain ⟨-, a, b, hab, rfl⟩ := mem_filter.1 he
          by_cases ha : a ≠ i ∧ a ≠ j
          · exact ⟨φ (Sum.inl a), by simp, mem_insert_of_mem (mem_image_of_mem _
              (mem_erase.2 ⟨ha.2, mem_erase.2 ⟨ha.1, mem_univ _⟩⟩))⟩
          by_cases hb : b ≠ i ∧ b ≠ j
          · exact ⟨φ (Sum.inl b), by simp, mem_insert_of_mem (mem_image_of_mem _
              (mem_erase.2 ⟨hb.2, mem_erase.2 ⟨hb.1, mem_univ _⟩⟩))⟩
          have h3 : s(a, b) = s(i, j) := by
            rw [Sym2.eq_iff]
            have ha' : a = i ∨ a = j := by tauto
            have hb' : b = i ∨ b = j := by tauto
            rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
            · exact absurd rfl hab
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact absurd rfl hab
          refine ⟨φ (Sum.inr ⟨col s(a, b), hC hab⟩), by simp, mem_insert.2 (Or.inl ?_)⟩
          simp only [h3]
        · rw [card_insert_of_notMem (by simp),
            card_image_of_injective _ hinj,
            card_erase_of_mem (mem_erase.2 ⟨hij.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _),
            card_univ, Fintype.card_fin]
          omega
  -- the hypergraph of the other triples
  let G : Finset (Finset (Fin (m + 1 + c))) := univ.powersetCard 3 \ H
  have memG : ∀ e, e ∈ G ↔ #e = 3 ∧ e ∉ H := by intro e; simp [G]
  have hcl : ∀ v, ∃ S, IsClique G S ∧ #S + m = m + 1 + c ∧ v ∉ S := by
    intro v
    obtain ⟨S, hS, hSc, hvS⟩ := hmin v
    refine ⟨Sᶜ, ?_, ?_, fun h => mem_compl.1 h hvS⟩
    · intro e he he3
      refine (memG e).2 ⟨he3, fun heH => ?_⟩
      obtain ⟨x, hx, hxS⟩ := hS e heH
      exact mem_compl.1 (he hx) hxS
    · rw [card_compl, Fintype.card_fin]; omega
  refine ⟨G, fun e he => ((memG e).1 he).1, ?_, ?_, hcl⟩
  · intro S hS
    have h3 := htau Sᶜ (by
      intro e he
      by_contra hcon
      push Not at hcon
      have h4 := hS e (fun x hx => by simpa using hcon x hx) (hH3 e he)
      exact ((memG e).1 h4).2 he)
    rw [card_compl, Fintype.card_fin] at h3
    have := card_le_univ S
    rw [Fintype.card_fin] at this
    omega
  · obtain ⟨S, h3, h4, -⟩ := hcl (φ (Sum.inl 0))
    exact ⟨S, h3, h4⟩

/-- **The bound is attained.** For every `m ≥ 1` there is a `3`-uniform hypergraph with
`(m + 2).choose 2` vertices whose largest cliques miss exactly `m` vertices and have no common
vertex. -/
theorem bound_attained {m : ℕ} (hm : 1 ≤ m) : Unpierced ((m + 2).choose 2) m := by
  have p2 : (m + 2).choose 2 = m + 1 + (m + 1).choose 2 := by
    rw [Nat.choose_succ_succ' (m + 1) 1, Nat.choose_one_right]
  let ε := Fintype.equivFin (Sym2 (Fin (m + 1)))
  have hinj : Function.Injective fun e => (ε e).val := Fin.val_injective.comp ε.injective
  rw [p2]
  refine Colouring.unpierced hm (col := fun e => (ε e).val) ⟨fun i j j' _ _ h => ?_, ?_⟩
  · exact Sym2.congr_right.1 (hinj h)
  · rw [card_image_of_injective _ hinj, card_edges]

/-- If `m ≥ 3` and `(m + 1).choose 2 < n ≤ (m + 2).choose 2`, then there is a hypergraph on `n`
vertices whose largest cliques have `n - m` vertices and no common vertex. -/
lemma unpierced {n m : ℕ} (hm : 3 ≤ m) (h1 : (m + 1).choose 2 < n) (h2 : n ≤ (m + 2).choose 2) :
    Unpierced n m := by
  have p1 : (m + 1).choose 2 = m + m.choose 2 := by
    rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right]
  have p2 : (m + 2).choose 2 = m + 1 + (m + 1).choose 2 := by
    rw [Nat.choose_succ_succ' (m + 1) 1, Nat.choose_one_right]
  obtain ⟨c, rfl⟩ : ∃ c, n = m + 1 + c := ⟨n - (m + 1), by omega⟩
  obtain ⟨col, hcol⟩ : ∃ col, Colouring (m + 1) c col :=
    Colouring.mono (colouring_base hm) (by omega) (by omega)
  exact hcol.unpierced (by omega)

/-- A hypergraph on `n ≥ 1` vertices whose largest cliques have `n - m` vertices and no common vertex
has at most `(m + 2).choose 2` vertices. -/
lemma Unpierced.le {n m : ℕ} (hn : 1 ≤ n) (h : Unpierced n m) : n ≤ (m + 2).choose 2 := by
  obtain ⟨G, -, hmax, -, hcom⟩ := h
  have hm : 1 ≤ m := by
    obtain ⟨S, -, hS, hv⟩ := hcom ⟨0, hn⟩
    have := card_lt_univ_of_notMem hv
    rw [Fintype.card_fin] at this
    omega
  have h1 := card_common_ge G m hm fun S hS => by
    have := hmax S hS
    rw [Fintype.card_fin]
    omega
  simp only [Fintype.card_fin] at h1
  have h2 : (univ.filter fun v => ∀ S, IsClique G S → #S = n - m → v ∈ S) = ∅ := by
    rw [filter_eq_empty_iff]
    intro v _ hv
    obtain ⟨S, hS, hSc, hvS⟩ := hcom v
    exact hvS (hv S hS (by omega))
  rw [h2, card_empty] at h1
  omega

/-- **The least defect.** Let `n ≥ 7`. The least `m` for which there is a `3`-uniform hypergraph on
`n` vertices whose largest cliques have `n - m` vertices and no common vertex is the least `m` with
`n ≤ (m + 2).choose 2`. -/
theorem least_defect {n : ℕ} (hn : 7 ≤ n) (m : ℕ) :
    IsLeast {m | Unpierced n m} m ↔ IsLeast {m | n ≤ (m + 2).choose 2} m := by
  have key : ∀ m, IsLeast {m | n ≤ (m + 2).choose 2} m → IsLeast {m | Unpierced n m} m := by
    rintro m ⟨h1, h2⟩
    have h1 : n ≤ (m + 2).choose 2 := h1
    have hm : 3 ≤ m := by
      by_contra hlt
      have : (m + 2).choose 2 ≤ (4).choose 2 := Nat.choose_le_choose 2 (by omega)
      have h4 : (4).choose 2 = 6 := by decide
      omega
    refine ⟨unpierced hm ?_ h1, fun m' hm' => h2 (Unpierced.le (by omega) hm')⟩
    by_contra hcon
    have h3 : n ≤ (m - 1 + 2).choose 2 := by
      rw [show m - 1 + 2 = m + 1 by omega]; omega
    have := h2 h3
    omega
  refine ⟨fun h => ?_, key m⟩
  have hex : ∃ m, n ≤ (m + 2).choose 2 := by
    refine ⟨n, ?_⟩
    have := choose_two_mul n
    nlinarith
  have h1 : IsLeast {m | n ≤ (m + 2).choose 2} (Nat.find hex) :=
    ⟨Nat.find_spec hex, fun m' hm' => Nat.find_min' hex hm'⟩
  rwa [h.unique (key _ h1)]

/-- The least `m` with `n ≤ (m + 2).choose 2` differs from `√(2n)` by less than two. -/
theorem least_defect_asymptotic {n m : ℕ} (hn : 2 ≤ n)
    (h : IsLeast {m | n ≤ (m + 2).choose 2} m) :
    (m : ℝ) < √(2 * n) ∧ √(2 * n) < m + 2 := by
  obtain ⟨h1, h2⟩ := h
  have h1 : n ≤ (m + 2).choose 2 := h1
  have hm : 1 ≤ m := by
    by_contra hlt
    have : (m + 2).choose 2 ≤ (2).choose 2 := Nat.choose_le_choose 2 (by omega)
    have h4 : (2).choose 2 = 1 := by decide
    omega
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h3 : (r + 2).choose 2 < n := by
    by_contra hcon
    have := h2 (not_lt.1 hcon : n ≤ (r + 2).choose 2)
    omega
  have h4 := choose_two_mul (r + 1)
  have h5 := choose_two_mul r
  have h6 : (r + 2) * (r + 1) < 2 * n := by omega
  have h7 : 2 * n ≤ (r + 1 + 2) * (r + 1 + 1) := by omega
  have h8 : ((r : ℝ) + 2) * (r + 1) < 2 * n := by exact_mod_cast h6
  have h9 : (2 * n : ℝ) ≤ (r + 1 + 2) * (r + 1 + 1) := by exact_mod_cast h7
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  push_cast
  constructor
  · rw [Real.lt_sqrt (by positivity)]; nlinarith
  · rw [Real.sqrt_lt' (by positivity)]; nlinarith

end SP
