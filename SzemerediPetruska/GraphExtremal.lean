module

public import SzemerediPetruska.Graph

/-!
# Equality in the bound for graphs

`SP.graph_extremal`: if a graph with property `Π(T)` has `|E| + |V| = (T + 2).choose 2`, where `V` is
the set of non-isolated vertices, then, without its isolated vertices, it is the complete graph with
`T + 1` vertices, or `T = 3` and it is the cycle with five vertices, or it consists of `k` disjoint
stars with `s` leaves each, `T + 1 = k + s` and `s ∈ {k - 1, k}`.
-/

@[expose] public section

namespace SP

open Finset
open scoped Classical

variable {α : Type*} [Fintype α]

/-- Every two different non-isolated vertices are adjacent. -/
def IsCompl (G : SimpleGraph α) : Prop := ∀ u ∈ verts G, ∀ v ∈ verts G, u ≠ v → G.Adj u v

/-- The edges of `G` form a cycle with five vertices. -/
def IsC5 (G : SimpleGraph α) : Prop :=
  ∃ f : Fin 5 → α, Function.Injective f ∧
    ∀ u v, G.Adj u v ↔ ∃ i, (u = f i ∧ v = f (i + 1)) ∨ (v = f i ∧ u = f (i + 1))

/-- The edges of `G` form disjoint stars with the centres in `A` and with `s` leaves each. -/
structure IsStars (G : SimpleGraph α) (A : Finset α) (s : ℕ) : Prop where
  edge : ∀ u v, G.Adj u v → u ∈ A ∨ v ∈ A
  leaf : ∀ c ∈ A, ∀ v, G.Adj c v → v ∉ A ∧ ∀ w, G.Adj v w → w = c
  deg : ∀ c ∈ A, #(nb G c) = s

/-! ### Counting in stars -/

namespace IsStars

variable {G : SimpleGraph α} {A : Finset α} {s : ℕ}

lemma unique (h : IsStars G A s) {c c' z : α} (hc : c ∈ A) (hc' : c' ∈ A)
    (h1 : z = c ∨ G.Adj c z) (h2 : z = c' ∨ G.Adj c' z) : c = c' := by
  rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
  · rfl
  · exact absurd hc (h.leaf _ hc' _ h2).1
  · exact absurd hc' (h.leaf _ hc _ h1).1
  · exact (h.leaf _ hc' _ h2).2 _ h1.symm

/-- If `B` contains `S` and, for every centre in `A₁`, a vertex of its star outside of `S`, then
`B` has at least `#S + #A₁` elements. -/
lemma count (h : IsStars G A s) {A₁ S B : Finset α} (hA : A₁ ⊆ A) (hS : S ⊆ B)
    (hz : ∀ c ∈ A₁, ∃ z ∈ B, z ∉ S ∧ (z = c ∨ G.Adj c z)) : #S + #A₁ ≤ #B := by
  choose! z hzB hzS hzc using hz
  have hinj : Set.InjOn z A₁ := by
    intro a ha b hb hab
    have ha := mem_coe.1 ha
    have hb := mem_coe.1 hb
    exact h.unique (hA ha) (hA hb) (hzc a ha) (hab ▸ hzc b hb)
  have hdis : Disjoint S (A₁.image z) := by
    rw [disjoint_right]
    intro v hv
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hv
    exact hzS a ha
  rw [← card_image_of_injOn hinj, ← card_union_of_disjoint hdis]
  refine card_le_card (union_subset hS ?_)
  intro v hv
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hv
  exact hzB a ha

lemma exists_leaf (h : IsStars G A s) (hs : 1 ≤ s) {c : α} (hc : c ∈ A) : ∃ v, G.Adj c v := by
  obtain ⟨v, hv⟩ := card_pos.1 (by rw [h.deg c hc]; omega : 0 < #(nb G c))
  exact ⟨v, mem_nb.1 hv⟩

lemma pick (h : IsStars G A s) (hs : 1 ≤ s) {c : α} (hc : c ∈ A) {B : Finset α}
    (hB : ∀ v, G.Adj c v → c ∈ B ∨ v ∈ B) : ∃ z ∈ B, z = c ∨ G.Adj c z := by
  obtain ⟨v, hv⟩ := h.exists_leaf hs hc
  rcases hB v hv with h1 | h1
  · exact ⟨c, h1, Or.inl rfl⟩
  · exact ⟨v, h1, Or.inr hv⟩

lemma pick_ne (h : IsStars G A s) (hs : 2 ≤ s) {c : α} (hc : c ∈ A) {B : Finset α}
    (hB : ∀ v, G.Adj c v → c ∈ B ∨ v ∈ B) {w : α} (hw : w ∉ A) :
    ∃ z ∈ B, z ≠ w ∧ (z = c ∨ G.Adj c z) := by
  by_cases hcB : c ∈ B
  · exact ⟨c, hcB, fun h => hw (h ▸ hc), Or.inl rfl⟩
  obtain ⟨v, hv, hvw⟩ := exists_mem_ne (by rw [h.deg c hc]; omega : 1 < #(nb G c)) w
  have hv := mem_nb.1 hv
  exact ⟨v, (hB v hv).resolve_left hcB, hvw, Or.inr hv⟩

/-- A set that meets all edges has at least as many elements as there are centres. -/
lemma cover (h : IsStars G A s) (hs : 1 ≤ s) {D : Finset α}
    (hD : ∀ u v, G.Adj u v → u ∈ D ∨ v ∈ D) : #A ≤ #D := by
  have := h.count (A₁ := A) (S := ∅) (B := D) Subset.rfl (empty_subset _) (by
    intro c hc
    obtain ⟨z, hz, hz'⟩ := h.pick hs hc (B := D) (fun v hv => hD c v hv)
    exact ⟨z, hz, notMem_empty _, hz'⟩)
  simpa using this

end IsStars

/-! ### Exchanging the ends of an edge -/

/-- The graph in which the vertices `x` and `y` are exchanged. -/
noncomputable def sw (G : SimpleGraph α) (x y : α) : SimpleGraph α := G.comap (Equiv.swap x y)

omit [Fintype α] in
lemma sw_adj {G : SimpleGraph α} {x y u v : α} :
    (sw G x y).Adj u v ↔ G.Adj (Equiv.swap x y u) (Equiv.swap x y v) := Iff.rfl

omit [Fintype α] in
lemma sw_x {G : SimpleGraph α} {x y a : α} (h1 : a ≠ x) (h2 : a ≠ y) :
    (sw G x y).Adj x a ↔ G.Adj y a := by
  rw [sw_adj, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1 h2]

omit [Fintype α] in
lemma sw_y {G : SimpleGraph α} {x y a : α} (h1 : a ≠ x) (h2 : a ≠ y) :
    (sw G x y).Adj y a ↔ G.Adj x a := by
  rw [sw_adj, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1 h2]

omit [Fintype α] in
lemma sw_xy {G : SimpleGraph α} {x y : α} (h : G.Adj x y) : (sw G x y).Adj x y := by
  rw [sw_adj, Equiv.swap_apply_left, Equiv.swap_apply_right]; exact h.symm

omit [Fintype α] in
lemma contr_adj {G : SimpleGraph α} {x y u v : α} : (contr G x y).Adj u v ↔
    G.Adj u v ∧ u ≠ y ∧ v ≠ y ∧ (u = x → G.Adj y v) ∧ (v = x → G.Adj y u) := Iff.rfl

omit [Fintype α] in
lemma sw_contr {G : SimpleGraph α} {x y : α} (hxy : G.Adj x y) :
    contr (sw G x y) x y = contr G x y := by
  have hne := hxy.ne
  ext u v
  rw [contr_adj, contr_adj]
  by_cases huy : u = y
  · simp [huy]
  by_cases hvy : v = y
  · simp [hvy]
  by_cases hux : u = x
  · subst hux
    by_cases hvu : v = u
    · subst hvu
      constructor <;> intro h <;> exact absurd h.1 (SimpleGraph.irrefl _)
    · rw [sw_x hvu hvy, sw_y hvu hvy]
      simp [hvu, hvy, huy]
      tauto
  · by_cases hvx : v = x
    · subst hvx
      rw [SimpleGraph.adj_comm _ u v, sw_x hux huy, sw_y hux huy, G.adj_comm u v]
      simp [hux, huy, hvy]
      tauto
    · rw [sw_adj, Equiv.swap_apply_of_ne_of_ne hux huy, Equiv.swap_apply_of_ne_of_ne hvx hvy]
      simp [hux, hvx]

omit [Fintype α] in
lemma sw_prop {G : SimpleGraph α} {T : ℕ} (h : PropPi G T) (x y : α) : PropPi (sw G x y) T := by
  intro u v huv
  obtain ⟨B, h1, h2, h3, h4⟩ := h _ _ huv
  refine ⟨B.map (Equiv.swap x y).toEmbedding, ?_, ?_, by rwa [card_map], ?_⟩
  · simpa [mem_map_equiv] using h1
  · simpa [mem_map_equiv] using h2
  · intro a b hab hne
    have := h4 _ _ hab (sym2_ne
      (fun e1 e2 => hne (by rw [(Equiv.swap x y).injective e1, (Equiv.swap x y).injective e2]))
      (fun e1 e2 => hne (by
        rw [(Equiv.swap x y).injective e1, (Equiv.swap x y).injective e2, Sym2.eq_swap])))
    simpa [mem_map_equiv] using this

/-! ### The contracted graph is a union of stars -/

section Stars

variable {G : SimpleGraph α} {x y : α} {A : Finset α} {s n : ℕ}

omit [Fintype α] in
lemma edge_ne {u v x a : α} (h1 : u ≠ x ∨ v ≠ a) (h2 : u ≠ a ∨ v ≠ x) : s(u, v) ≠ s(x, a) :=
  sym2_ne (fun e1 e2 => h1.elim (fun h => h e1) fun h => h e2)
    (fun e1 e2 => h2.elim (fun h => h e1) fun h => h e2)

/-- The contracted edge is a centre: every neighbour of `x` is a neighbour of `y`. -/
lemma centre_case (h : PropPi G (n + 1)) (hxy : G.Adj x y) (hs : IsStars (contr G x y) A s)
    (h1 : 1 ≤ s) (hk : n + 1 = #A + s) (hx : x ∈ A) {a : α} (hxa : G.Adj x a) (hay : a ≠ y) :
    G.Adj y a := by
  by_contra hya
  obtain ⟨B, hxB, haB, hc, hB⟩ := h x a hxa
  have hyB : y ∈ B := (hB x y hxy (edge_ne (Or.inr hay.symm) (Or.inl hxa.ne))).resolve_left hxB
  have hC : ∀ v, (contr G x y).Adj x v → v ∈ B := fun v hv =>
    (hB x v hv.1 (edge_ne (Or.inr fun e => hya (e ▸ hv.2.2.2.1 rfl))
      (Or.inl hxa.ne))).resolve_left hxB
  have hstar : ∀ c ∈ A, ∀ z, (z = c ∨ (contr G x y).Adj c z) → z ≠ y := by
    rintro c hc z (rfl | hz)
    · obtain ⟨v, hv⟩ := hs.exists_leaf h1 hc
      exact hv.2.1
    · exact hz.2.2.1
  have hcount := hs.count (A₁ := A.erase x) (S := insert y (nb (contr G x y) x)) (B := B)
    (erase_subset _ _) (by
      intro v hv
      rcases mem_insert.1 hv with rfl | hv
      · exact hyB
      · exact hC v (mem_nb.1 hv)) (by
      intro c hc
      obtain ⟨hcx, hcA⟩ := mem_erase.1 hc
      obtain ⟨z, hzB, hz⟩ := hs.pick h1 hcA (B := B) (fun v hv =>
        hB c v hv.1 (edge_ne (Or.inl hcx) (Or.inr fun e => (hs.leaf c hcA v hv).1 (e ▸ hx))))
      refine ⟨z, hzB, ?_, hz⟩
      rw [mem_insert, mem_nb]
      rintro (h2 | h2)
      · exact hstar c hcA z hz h2
      · exact hcx (hs.unique hcA hx hz (Or.inr h2)))
  rw [card_insert_of_notMem (by rw [mem_nb]; exact fun h => h.2.2.1 rfl), hs.deg x hx,
    card_erase_of_mem hx] at hcount
  have := card_pos.2 ⟨x, hx⟩
  omega

/-- The contracted edge is a leaf of a star with centre `c₁`: every neighbour of `x` other than `y`
and `c₁` is another leaf of this star. -/
lemma leafvertex_case (h : PropPi G (n + 1)) (hxy : G.Adj x y) (hs : IsStars (contr G x y) A s)
    (h2 : 2 ≤ s) (hk : n + 1 = #A + s) {c₁ : α} (hc₁ : c₁ ∈ A) (hx : (contr G x y).Adj c₁ x)
    {a : α} (hxa : G.Adj x a) (hay : a ≠ y) (hac : a ≠ c₁) : (contr G x y).Adj c₁ a := by
  by_contra hna
  have hxA : x ∉ A := (hs.leaf c₁ hc₁ x hx).1
  have hc₁y : c₁ ≠ y := hx.2.1
  have hc₁x : c₁ ≠ x := hx.1.ne
  have hstar : ∀ c ∈ A, ∀ z, (z = c ∨ (contr G x y).Adj c z) → z ≠ y := by
    rintro c hc z (rfl | hz)
    · obtain ⟨v, hv⟩ := hs.exists_leaf (by omega) hc
      exact hv.2.1
    · exact hz.2.2.1
  have hpos := card_pos.2 ⟨c₁, hc₁⟩
  by_cases haA : a ∈ A
  · obtain ⟨B, hxB, haB, hc, hB⟩ := h x a hxa
    have hcount := hs.count (A₁ := (A.erase c₁).erase a)
      (S := insert y (insert c₁ (nb (contr G x y) a))) (B := B)
      ((erase_subset _ _).trans (erase_subset _ _)) (by
        intro v hv
        rcases mem_insert.1 hv with rfl | hv
        · exact (hB x _ hxy (edge_ne (Or.inr hay.symm) (Or.inl hxa.ne))).resolve_left hxB
        rcases mem_insert.1 hv with rfl | hv
        · exact (hB x _ hx.1.symm (edge_ne (Or.inr hac.symm) (Or.inl hxa.ne))).resolve_left hxB
        · have hv := mem_nb.1 hv
          refine (hB a v hv.1 (edge_ne (Or.inl hxa.ne') (Or.inr ?_))).resolve_left haB
          rintro rfl
          exact hac ((hs.leaf c₁ hc₁ v hx).2 a hv.symm)) (by
        intro c hc
        obtain ⟨hca, hc⟩ := mem_erase.1 hc
        obtain ⟨hcc, hcA⟩ := mem_erase.1 hc
        obtain ⟨z, hzB, hz⟩ := hs.pick (by omega) hcA (B := B) (fun v hv =>
          hB c v hv.1 (edge_ne (Or.inl fun e => hxA (e ▸ hcA)) (Or.inl hca)))
        refine ⟨z, hzB, ?_, hz⟩
        rw [mem_insert, mem_insert, mem_nb]
        rintro (h3 | h3 | h3)
        · exact hstar c hcA z hz h3
        · exact hcc (hs.unique hcA hc₁ hz (Or.inl h3))
        · exact hca (hs.unique hcA haA hz (Or.inr h3)))
    have e1 := card_erase_add_one (mem_erase.2 ⟨hac, haA⟩)
    have e2 := card_erase_add_one hc₁
    rw [card_insert_of_notMem, card_insert_of_notMem, hs.deg a haA] at hcount
    · omega
    · rw [mem_nb]; exact fun h => (hs.leaf a haA c₁ h).1 hc₁
    · rw [mem_insert, mem_nb]
      rintro (h3 | h3)
      · exact hc₁y h3.symm
      · exact h3.2.2.1 rfl
  · obtain ⟨B, hxB, hcB, hc, hB⟩ := h x c₁ hx.1.symm
    have hcount := hs.count (A₁ := A.erase c₁)
      (S := insert a (insert y ((nb (contr G x y) c₁).erase x))) (B := B) (erase_subset _ _) (by
        intro v hv
        rcases mem_insert.1 hv with rfl | hv
        · exact (hB x _ hxa (edge_ne (Or.inr hac) (Or.inl hc₁x.symm))).resolve_left hxB
        rcases mem_insert.1 hv with rfl | hv
        · exact (hB x _ hxy (edge_ne (Or.inr hc₁y.symm) (Or.inl hc₁x.symm))).resolve_left hxB
        · obtain ⟨hvx, hv⟩ := mem_erase.1 hv
          exact (hB c₁ v (mem_nb.1 hv).1 (edge_ne (Or.inl hc₁x) (Or.inr hvx))).resolve_left hcB) (by
        intro c hc
        obtain ⟨hcc, hcA⟩ := mem_erase.1 hc
        obtain ⟨z, hzB, hza, hz⟩ := hs.pick_ne h2 hcA (B := B) (fun v hv =>
          hB c v hv.1 (edge_ne (Or.inl fun e => hxA (e ▸ hcA)) (Or.inl hcc))) haA
        refine ⟨z, hzB, ?_, hz⟩
        rw [mem_insert, mem_insert, mem_erase, mem_nb]
        rintro (h3 | h3 | h3)
        · exact hza h3
        · exact hstar c hcA z hz h3
        · exact hcc (hs.unique hcA hc₁ hz (Or.inr h3.2)))
    have e1 := card_erase_add_one (mem_nb.2 hx)
    have e2 := card_erase_add_one hc₁
    rw [hs.deg c₁ hc₁] at e1
    rw [card_insert_of_notMem, card_insert_of_notMem] at hcount
    · omega
    · rw [mem_erase, mem_nb]; exact fun h => h.2.2.2.1 rfl
    · rw [mem_insert, mem_erase, mem_nb]
      rintro (h3 | h3)
      · exact hay h3
      · exact hna h3.2

/-! ### The ends of the contracted edge have no common neighbour

Here `G'` is the graph `G` without the vertices `x` and `y`. -/

section NoCommon

variable {G' : SimpleGraph α}

/-- The hypotheses of this part, which are symmetric in `x` and `y`. -/
structure Sep (G G' : SimpleGraph α) (x y : α) (A : Finset α) (s n : ℕ) : Prop where
  prop : PropPi G (n + 1)
  hxy : G.Adj x y
  adj : ∀ u v, G'.Adj u v ↔ G.Adj u v ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y
  no : ∀ w, G.Adj x w → ¬ G.Adj y w
  stars : IsStars G' A s
  two : 2 ≤ s
  le : s ≤ #A
  hk : n + 1 = #A + s

namespace Sep

lemma symm (h : Sep G G' x y A s n) : Sep G G' y x A s n where
  prop := h.prop
  hxy := h.hxy.symm
  adj u v := by rw [h.adj]; tauto
  no w h1 h2 := h.no w h2 h1
  stars := h.stars
  two := h.two
  le := h.le
  hk := h.hk

lemma ne_of_star (h : Sep G G' x y A s n) {c z : α} (hc : c ∈ A) (hz : z = c ∨ G'.Adj c z) :
    z ≠ x ∧ z ≠ y := by
  rcases hz with rfl | hz
  · obtain ⟨v, hv⟩ := h.stars.exists_leaf (by have := h.two; omega) hc
    exact ⟨((h.adj _ _).1 hv).2.1, ((h.adj _ _).1 hv).2.2.1⟩
  · exact ((h.adj _ _).1 hz).2.2.2

/-- No neighbour of `x` is a centre. -/
lemma not_centre (h : Sep G G' x y A s n) {a : α} (hxa : G.Adj x a) (hay : a ≠ y) : a ∉ A := by
  intro haA
  obtain ⟨B, hxB, haB, hc, hB⟩ := h.prop x a hxa
  have hs := h.stars
  have h2 := h.two
  have hk := h.hk
  have hcount := hs.count (A₁ := A.erase a) (S := insert y (nb G' a)) (B := B)
    (erase_subset _ _) (by
      intro v hv
      rcases mem_insert.1 hv with rfl | hv
      · exact (hB x _ h.hxy (edge_ne (Or.inr hay.symm) (Or.inl hxa.ne))).resolve_left hxB
      · have hv := (h.adj _ _).1 (mem_nb.1 hv)
        exact (hB a v hv.1 (edge_ne (Or.inl hxa.ne') (Or.inr hv.2.2.2.1))).resolve_left haB) (by
      intro c hc
      obtain ⟨hca, hcA⟩ := mem_erase.1 hc
      obtain ⟨z, hzB, hz⟩ := hs.pick (by omega) hcA (B := B) (fun v hv =>
        hB c v ((h.adj _ _).1 hv).1
          (edge_ne (Or.inl (h.ne_of_star hcA (Or.inl rfl)).1) (Or.inl hca)))
      refine ⟨z, hzB, ?_, hz⟩
      rw [mem_insert, mem_nb]
      rintro (h3 | h3)
      · exact (h.ne_of_star hcA hz).2 h3
      · exact hca (hs.unique hcA haA hz (Or.inr h3)))
  have e := card_erase_add_one haA
  rw [card_insert_of_notMem (by rw [mem_nb, h.adj]; tauto), hs.deg a haA] at hcount
  omega

/-- If `x` has a neighbour in a star, then `x` is the only neighbour of `y`. -/
lemma only (h : Sep G G' x y A s n) {c a b : α} (hc : c ∈ A) (hca : G'.Adj c a)
    (hxa : G.Adj x a) (hyb : G.Adj y b) : b = x := by
  by_contra hbx
  have hs := h.stars
  have h2 := h.two
  have hk := h.hk
  have hay : a ≠ y := ((h.adj _ _).1 hca).2.2.2.2
  have hax : a ≠ x := hxa.ne'
  have hby : b ≠ y := hyb.ne'
  have haA := h.not_centre hxa hay
  have hbA := h.symm.not_centre hyb hbx
  have hab : a ≠ b := by rintro rfl; exact h.no a hxa hyb
  -- another star with centre `i`, and a leaf `a'` in it
  obtain ⟨i, hi, hic, a', ha', hba'⟩ : ∃ i ∈ A, i ≠ c ∧ ∃ a', G'.Adj i a' ∧
      (G'.Adj i b → a' = b) := by
    by_cases hex : ∃ i ∈ A, i ≠ c ∧ G'.Adj i b
    · obtain ⟨i, hi, hic, hib⟩ := hex
      exact ⟨i, hi, hic, b, hib, fun _ => rfl⟩
    · push Not at hex
      obtain ⟨i, hi, hic⟩ := exists_mem_ne (by have := h.le; omega : 1 < #A) c
      obtain ⟨a', ha'⟩ := hs.exists_leaf (by omega) hi
      exact ⟨i, hi, hic, a', ha', fun hib => absurd hib (hex i hi hic)⟩
  have hi' := (h.adj _ _).1 ha'
  have ha'A := (hs.leaf i hi a' ha').1
  obtain ⟨B, hiB, haB, hcard, hB⟩ := h.prop i a' hi'.1
  -- `B` cannot contain one of `x`, `y` and a further vertex
  have key : ∀ t w, t ∈ B → w ∈ B → t ∉ A → ¬ G'.Adj i t → (w = x ∨ w = y) → t ≠ w → False := by
    intro t w htB hwB htA hit hw htw
    have hwi : ¬ G'.Adj i w := by
      rw [h.adj]; rcases hw with rfl | rfl <;> tauto
    have hcount := hs.count (A₁ := A.erase i) (S := insert w (insert t ((nb G' i).erase a')))
      (B := B) (erase_subset _ _) (by
        intro v hv
        rcases mem_insert.1 hv with rfl | hv
        · exact hwB
        rcases mem_insert.1 hv with rfl | hv
        · exact htB
        · obtain ⟨hva, hv⟩ := mem_erase.1 hv
          exact (hB i v ((h.adj _ _).1 (mem_nb.1 hv)).1
            (edge_ne (Or.inr hva) (Or.inl hi'.1.ne))).resolve_left hiB) (by
        intro d hd
        obtain ⟨hdi, hdA⟩ := mem_erase.1 hd
        obtain ⟨z, hzB, hzt, hz⟩ := hs.pick_ne h2 hdA (B := B) (fun v hv =>
          hB d v ((h.adj _ _).1 hv).1
            (edge_ne (Or.inl hdi) (Or.inl fun e => ha'A (e ▸ hdA)))) htA
        refine ⟨z, hzB, ?_, hz⟩
        rw [mem_insert, mem_insert, mem_erase, mem_nb]
        rintro (h3 | h3 | h3)
        · have := h.ne_of_star hdA hz
          rcases hw with rfl | rfl
          · exact this.1 h3
          · exact this.2 h3
        · exact hzt h3
        · exact hdi (hs.unique hdA hi hz (Or.inr h3.2)))
    have e1 := card_erase_add_one (mem_nb.2 ha')
    have e2 := card_erase_add_one hi
    rw [hs.deg i hi] at e1
    rw [card_insert_of_notMem, card_insert_of_notMem] at hcount
    · omega
    · rw [mem_erase, mem_nb]; exact fun h => hit h.2
    · rw [mem_insert, mem_erase, mem_nb]
      rintro (h3 | h3)
      · exact htw h3.symm
      · exact hwi h3.2
  have hia : ¬ G'.Adj i a := fun h3 => hic ((hs.leaf c hc a hca).2 i h3.symm)
  have hiy : ¬ G'.Adj i y := by rw [h.adj]; tauto
  have hyA : y ∉ A := fun hy => (h.ne_of_star hy (Or.inl rfl)).2 rfl
  have haB' : a ∉ B := by
    intro haB'
    rcases hB x y h.hxy (edge_ne (Or.inl hi'.2.1.symm) (Or.inl hi'.2.2.2.1.symm)) with h3 | h3
    · exact key a x haB' h3 haA hia (Or.inl rfl) hax
    · exact key a y haB' h3 haA hia (Or.inr rfl) hay
  have hxB : x ∈ B :=
    (hB x a hxa (edge_ne (Or.inl hi'.2.1.symm) (Or.inl hi'.2.2.2.1.symm))).resolve_right haB'
  have hbB : b ∉ B := by
    intro hbB
    refine key b x hbB hxB hbA (fun hib => ?_) (Or.inl rfl) hbx
    exact haB (hba' hib ▸ hbB)
  have hyB : y ∈ B :=
    (hB y b hyb (edge_ne (Or.inl hi'.2.2.1.symm) (Or.inl hi'.2.2.2.2.symm))).resolve_right hbB
  exact key y x hyB hxB hyA hiy (Or.inl rfl) h.hxy.ne'

/-- `x` is not adjacent to all leaves of a star. -/
lemma not_all (h : Sep G G' x y A s n) {c : α} (hc : c ∈ A) : ∃ v, G'.Adj c v ∧ ¬ G.Adj x v := by
  by_contra hcon
  push Not at hcon
  have hs := h.stars
  have h2 := h.two
  have hk := h.hk
  obtain ⟨a', ha'⟩ := hs.exists_leaf (by omega) hc
  have hc' := (h.adj _ _).1 ha'
  have ha'A := (hs.leaf c hc a' ha').1
  have hxa := hcon a' ha'
  obtain ⟨B, hxB, haB, hcard, hB⟩ := h.prop x a' hxa
  have hcount := hs.count (A₁ := A.erase c) (S := insert y (insert c ((nb G' c).erase a')))
    (B := B) (erase_subset _ _) (by
      intro v hv
      rcases mem_insert.1 hv with rfl | hv
      · exact (hB x _ h.hxy (edge_ne (Or.inr hc'.2.2.2.2.symm) (Or.inl hxa.ne))).resolve_left hxB
      rcases mem_insert.1 hv with rfl | hv
      · exact (hB _ a' hc'.1 (edge_ne (Or.inl hc'.2.1) (Or.inl hc'.1.ne))).resolve_right haB
      · obtain ⟨hva, hv⟩ := mem_erase.1 hv
        exact (hB x v (hcon v (mem_nb.1 hv))
          (edge_ne (Or.inr hva) (Or.inl hxa.ne))).resolve_left hxB) (by
      intro d hd
      obtain ⟨hdc, hdA⟩ := mem_erase.1 hd
      obtain ⟨z, hzB, hz⟩ := hs.pick (by omega) hdA (B := B) (fun v hv =>
        hB d v ((h.adj _ _).1 hv).1 (edge_ne (Or.inl (h.ne_of_star hdA (Or.inl rfl)).1)
          (Or.inl fun e => ha'A (e ▸ hdA))))
      refine ⟨z, hzB, ?_, hz⟩
      rw [mem_insert, mem_insert, mem_erase, mem_nb]
      rintro (h3 | h3 | h3)
      · exact (h.ne_of_star hdA hz).2 h3
      · exact hdc (hs.unique hdA hc hz (Or.inl h3))
      · exact hdc (hs.unique hdA hc hz (Or.inr h3.2)))
  have e1 := card_erase_add_one (mem_nb.2 ha')
  have e2 := card_erase_add_one hc
  rw [hs.deg c hc] at e1
  rw [card_insert_of_notMem, card_insert_of_notMem] at hcount
  · omega
  · rw [mem_erase, mem_nb]; exact fun h => h.2.ne rfl
  · rw [mem_insert, mem_erase, mem_nb, h.adj]
    rintro (h3 | h3)
    · exact hc'.2.2.1 h3.symm
    · tauto

/-- If `x` has a neighbour in a star, then `x` has at most `s - 1` neighbours other than `y`. -/
lemma few (h : Sep G G' x y A s n) {c a : α} (hc : c ∈ A) (hca : G'.Adj c a)
    (hxa : G.Adj x a) : #((nb G x).erase y) + 1 ≤ s := by
  have hs := h.stars
  have h2 := h.two
  have hk := h.hk
  have hay : a ≠ y := ((h.adj _ _).1 hca).2.2.2.2
  obtain ⟨B, hxB, haB, hcard, hB⟩ := h.prop x a hxa
  have hcx := h.ne_of_star hc (Or.inl rfl)
  have hcount := hs.count (A₁ := A.erase c)
    (S := insert y (insert c (((nb G x).erase y).erase a))) (B := B) (erase_subset _ _) (by
      intro v hv
      rcases mem_insert.1 hv with rfl | hv
      · exact (hB x _ h.hxy (edge_ne (Or.inr hay.symm) (Or.inl hxa.ne))).resolve_left hxB
      rcases mem_insert.1 hv with rfl | hv
      · exact (hB _ a ((h.adj _ _).1 hca).1
          (edge_ne (Or.inl hcx.1) (Or.inl hca.ne))).resolve_right haB
      · obtain ⟨hva, hv⟩ := mem_erase.1 hv
        obtain ⟨-, hv⟩ := mem_erase.1 hv
        exact (hB x v (mem_nb.1 hv) (edge_ne (Or.inr hva) (Or.inl hxa.ne))).resolve_left hxB) (by
      intro d hd
      obtain ⟨hdc, hdA⟩ := mem_erase.1 hd
      have hdx := h.ne_of_star hdA (Or.inl rfl)
      by_cases hdB : d ∈ B
      · refine ⟨d, hdB, ?_, Or.inl rfl⟩
        rw [mem_insert, mem_insert, mem_erase, mem_erase, mem_nb]
        rintro (h3 | h3 | h3)
        · exact hdx.2 h3
        · exact hdc h3
        · exact h.not_centre h3.2.2 h3.2.1 hdA
      · obtain ⟨v, hv, hxv⟩ := h.not_all hdA
        refine ⟨v, (hB d v ((h.adj _ _).1 hv).1 (edge_ne (Or.inl hdx.1) (Or.inr
          ((h.adj _ _).1 hv).2.2.2.1))).resolve_left hdB, ?_, Or.inr hv⟩
        rw [mem_insert, mem_insert, mem_erase, mem_erase, mem_nb]
        rintro (h3 | h3 | h3)
        · exact ((h.adj _ _).1 hv).2.2.2.2 h3
        · exact (hs.leaf d hdA v hv).1 (h3 ▸ hc)
        · exact hxv h3.2.2)
  have e1 := card_erase_add_one (mem_erase.2 ⟨hay, mem_nb.2 hxa⟩)
  have e2 := card_erase_add_one hc
  rw [card_insert_of_notMem, card_insert_of_notMem] at hcount
  · omega
  · rw [mem_erase, mem_erase, mem_nb]; exact fun h3 => h.not_centre h3.2.2 h3.2.1 hc
  · rw [mem_insert, mem_erase, mem_erase]
    rintro (h3 | h3)
    · exact hcx.2 h3.symm
    · exact h3.2.1 rfl

end Sep

omit [Fintype α] in
lemma leaf_ne {G : SimpleGraph α} {v x w : α} (h : Lf G v x) (hw : G.Adj v w) : w = x := (h w).1 hw

lemma Ne_comm (G : SimpleGraph α) (x y : α) : Ne G x y = Ne G y x := by
  ext v; rw [mem_Ne, mem_Ne]; tauto

lemma pend_comm (G : SimpleGraph α) (x y : α) : pend G x y = pend G y x := by
  ext v; rw [mem_pend, mem_pend]; tauto

namespace Sep

/-- In the extremal case `x` has no neighbour in the stars. -/
lemma none (h : Sep G G' x y A s n) (ht : n ≤ #(Ne G x y) + #(pend G x y) + 1) {a w : α}
    (hxa : G.Adj x a) (haw : G'.Adj a w) : False := by
  have hk := h.hk
  have hle := h.le
  have hay : a ≠ y := ((h.adj _ _).1 haw).2.2.1
  have haA := h.not_centre hxa hay
  have hw : w ∈ A := (h.stars.edge a w haw).resolve_left haA
  have hf := h.few hw haw.symm hxa
  have hsub : Ne G x y ⊆ (nb G x).erase y := by
    intro v hv
    obtain ⟨h1, h2, h3 | h3⟩ := mem_Ne.1 hv
    · exact mem_erase.2 ⟨h2, mem_nb.2 h3⟩
    · exact absurd (h.only hw haw.symm hxa h3) h1
  have hsub2 : pend G x y ⊆ (Ne G x y).erase a := by
    intro v hv
    obtain ⟨h1, h2, h3⟩ := mem_pend.1 hv
    refine mem_erase.2 ⟨?_, mem_Ne.2 ⟨h1, h2, h3.imp (fun h => ((h x).2 rfl).symm)
      fun h => ((h y).2 rfl).symm⟩⟩
    rintro rfl
    have haw' := (h.adj _ _).1 haw
    rcases h3 with h3 | h3
    · exact haw'.2.2.2.1 (leaf_ne h3 haw'.1)
    · exact haw'.2.2.2.2 (leaf_ne h3 haw'.1)
  have c1 := card_le_card hsub
  have c2 := card_le_card hsub2
  have c3 := card_erase_add_one (mem_Ne.2 ⟨hxa.ne', hay, Or.inl hxa⟩ : a ∈ Ne G x y)
  omega

/-- Adding a new star with centre `x`. -/
lemma add (hxy : G.Adj x y)
    (hadj : ∀ u v, G'.Adj u v ↔ G.Adj u v ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y)
    (hs : IsStars G' A s) (h1 : 1 ≤ s) (hy : ∀ b, G.Adj y b → b = x)
    (hx : ∀ a, G.Adj x a → ∀ w, G.Adj a w → w = x) (hd : #(nb G x) = s) :
    IsStars G (insert x A) s ∧ #(insert x A) = #A + 1 := by
  have hA : ∀ c ∈ A, c ≠ x ∧ c ≠ y := by
    intro c hc
    obtain ⟨v, hv⟩ := hs.exists_leaf h1 hc
    exact ⟨((hadj _ _).1 hv).2.1, ((hadj _ _).1 hv).2.2.1⟩
  -- the neighbours of the old centres
  have hnb : ∀ c ∈ A, ∀ v, G.Adj c v → G'.Adj c v := by
    intro c hc v hv
    obtain ⟨w, hw⟩ := hs.exists_leaf h1 hc
    have hw := (hadj _ _).1 hw
    refine (hadj _ _).2 ⟨hv, (hA c hc).1, (hA c hc).2, ?_, ?_⟩
    · rintro rfl
      exact hw.2.2.2.1 (hx c hv.symm w hw.1)
    · rintro rfl
      exact (hA c hc).1 (hy c hv.symm)
  refine ⟨⟨?_, ?_, ?_⟩, card_insert_of_notMem fun h => (hA x h).1 rfl⟩
  · intro u v huv
    by_cases hux : u = x
    · exact Or.inl (hux ▸ mem_insert_self _ _)
    by_cases hvx : v = x
    · exact Or.inr (hvx ▸ mem_insert_self _ _)
    have huy : u ≠ y := by rintro rfl; exact hvx (hy v huv)
    have hvy : v ≠ y := by rintro rfl; exact hux (hy u huv.symm)
    exact (hs.edge u v ((hadj _ _).2 ⟨huv, hux, huy, hvx, hvy⟩)).imp (mem_insert_of_mem ·)
      (mem_insert_of_mem ·)
  · intro c hc v hv
    rcases mem_insert.1 hc with rfl | hcA
    · refine ⟨?_, fun w hw => hx v hv w hw⟩
      intro hvA
      rcases mem_insert.1 hvA with rfl | hvA
      · exact hv.ne rfl
      · exact ((hadj _ _).1 (hnb v hvA _ hv.symm)).2.2.2.1 rfl
    · have hv' := hnb c hcA v hv
      have hl := hs.leaf c hcA v hv'
      have hvv := (hadj _ _).1 hv'
      refine ⟨fun h => ?_, fun w hw => ?_⟩
      · rcases mem_insert.1 h with h | h
        · exact hvv.2.2.2.1 h
        · exact hl.1 h
      · refine hl.2 w ((hadj _ _).2 ⟨hw, hvv.2.2.2.1, hvv.2.2.2.2, ?_, ?_⟩)
        · rintro rfl
          exact (hA c hcA).1 (hx v hw.symm c hv.symm)
        · rintro rfl
          exact hvv.2.2.2.1 (hy v hw.symm)
  · intro c hc
    rcases mem_insert.1 hc with rfl | hc
    · exact hd
    · rw [← hs.deg c hc]
      congr 1
      ext v
      rw [mem_nb, mem_nb]
      exact ⟨hnb c hc v, fun h => ((hadj _ _).1 h).1⟩

/-- The extremal case: `G` is a union of stars, with one more star. -/
lemma stars_succ (h : Sep G G' x y A s n) (hA : #A ≤ s + 1)
    (ht : n = #(Ne G x y) + #(pend G x y) + 1) :
    ∃ A', IsStars G A' s ∧ #A' = #A + 1 ∧ #A = s := by
  have hs := h.stars
  have h2 := h.two
  have hk := h.hk
  have hle := h.le
  have hx : ∀ a, G.Adj x a → a ≠ y → ∀ w, G.Adj a w → w = x := by
    intro a hxa hay w haw
    by_contra hwx
    refine h.none ht.le hxa ((h.adj a w).2 ⟨haw, hxa.ne', hay, hwx, ?_⟩)
    rintro rfl
    exact h.no a hxa haw.symm
  have hy : ∀ a, G.Adj y a → a ≠ x → ∀ w, G.Adj a w → w = y := by
    intro a hya hax w haw
    by_contra hwy
    refine h.symm.none (by rw [Ne_comm, pend_comm]; exact ht.le) hya
      ((h.adj a w).2 ⟨haw, hax, hya.ne', ?_, hwy⟩)
    rintro rfl
    exact h.no a haw.symm hya
  have hpend : pend G x y = Ne G x y := by
    ext v
    rw [mem_pend, mem_Ne]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, h3.imp (fun h => ((h x).2 rfl).symm) fun h => ((h y).2 rfl).symm⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, h3.imp (fun h w => ⟨hx v h h2 w, fun e => e ▸ h.symm⟩)
        fun h w => ⟨hy v h h1 w, fun e => e ▸ h.symm⟩⟩
  rw [hpend] at ht
  have hAs : #A = s := by omega
  -- one of `x`, `y` has no other neighbour
  have hone : (∀ b, G.Adj y b → b = x) ∨ ∀ a, G.Adj x a → a = y := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨b, hyb, hbx⟩, ⟨a, hxa, hay⟩⟩ := hcon
    obtain ⟨c, hc⟩ := card_pos.1 (by omega : 0 < #A)
    obtain ⟨a', ha'⟩ := hs.exists_leaf (by omega) hc
    have hc' := (h.adj _ _).1 ha'
    have ha'A := (hs.leaf c hc a' ha').1
    obtain ⟨B, hcB, haB, hcard, hB⟩ := h.prop c a' hc'.1
    have noG' : ∀ t w, (t = x ∨ t = y ∨ t = a ∨ t = b) → ¬ G'.Adj t w := by
      intro t w ht htw
      have htw := (h.adj _ _).1 htw
      rcases ht with rfl | rfl | rfl | rfl
      · exact htw.2.1 rfl
      · exact htw.2.2.1 rfl
      · exact htw.2.2.2.1 (hx _ hxa hay w htw.1)
      · exact htw.2.2.2.2 (hy _ hyb hbx w htw.1)
    have hstar : ∀ d ∈ A, ∀ z, (z = d ∨ G'.Adj d z) →
        ¬ (z = x ∨ z = y ∨ z = a ∨ z = b) := by
      rintro d hd z (rfl | hz) h3
      · obtain ⟨v, hv⟩ := hs.exists_leaf (by omega) hd
        exact noG' _ v h3 hv
      · exact noG' _ d h3 hz.symm
    have hcs := hstar c hc c (Or.inl rfl)
    have has := hstar c hc a' (Or.inr ha')
    push Not at hcs has
    obtain ⟨w₁, hw₁, hw₁'⟩ : ∃ w ∈ B, w = x ∨ w = a := by
      rcases hB x a hxa (edge_ne (Or.inl hcs.1.symm) (Or.inl has.1.symm)) with h3 | h3
      · exact ⟨x, h3, Or.inl rfl⟩
      · exact ⟨a, h3, Or.inr rfl⟩
    obtain ⟨w₂, hw₂, hw₂'⟩ : ∃ w ∈ B, w = y ∨ w = b := by
      rcases hB y b hyb (edge_ne (Or.inl hcs.2.1.symm) (Or.inl has.2.1.symm)) with h3 | h3
      · exact ⟨y, h3, Or.inl rfl⟩
      · exact ⟨b, h3, Or.inr rfl⟩
    have hcount := hs.count (A₁ := A.erase c) (S := insert w₁ (insert w₂ ((nb G' c).erase a')))
      (B := B) (erase_subset _ _) (by
        intro v hv
        rcases mem_insert.1 hv with rfl | hv
        · exact hw₁
        rcases mem_insert.1 hv with rfl | hv
        · exact hw₂
        · obtain ⟨hva, hv⟩ := mem_erase.1 hv
          exact (hB c v ((h.adj _ _).1 (mem_nb.1 hv)).1
            (edge_ne (Or.inr hva) (Or.inl hc'.1.ne))).resolve_left hcB) (by
        intro d hd
        obtain ⟨hdc, hdA⟩ := mem_erase.1 hd
        obtain ⟨z, hzB, hz⟩ := hs.pick (by omega) hdA (B := B) (fun v hv =>
          hB d v ((h.adj _ _).1 hv).1
            (edge_ne (Or.inl hdc) (Or.inl fun e => ha'A (e ▸ hdA))))
        refine ⟨z, hzB, ?_, hz⟩
        have := hstar d hdA z hz
        rw [mem_insert, mem_insert, mem_erase, mem_nb]
        rintro (h3 | h3 | h3)
        · exact this (h3 ▸ by tauto)
        · exact this (h3 ▸ by tauto)
        · exact hdc (hs.unique hdA hc hz (Or.inr h3.2)))
    have e1 := card_erase_add_one (mem_nb.2 ha')
    have e2 := card_erase_add_one hc
    rw [hs.deg c hc] at e1
    rw [card_insert_of_notMem, card_insert_of_notMem] at hcount
    · omega
    · rw [mem_erase, mem_nb]
      exact fun h3 => hstar c hc w₂ (Or.inr h3.2) (by tauto)
    · rw [mem_insert, mem_erase, mem_nb]
      rintro (h3 | h3)
      · rcases hw₁' with rfl | rfl <;> rcases hw₂' with h4 | h4 <;> rw [h4] at h3
        · exact h.hxy.ne h3
        · exact hbx h3.symm
        · exact hay h3
        · exact h.no _ hxa (h3 ▸ hyb)
      · exact hstar c hc w₁ (Or.inr h3.2) (by tauto)
  rcases hone with hone | hone
  · have hd : #(nb G x) = s := by
      have : nb G x = insert y (Ne G x y) := by
        ext v
        rw [mem_nb, mem_insert, mem_Ne]
        constructor
        · intro hv
          by_cases hvy : v = y
          · exact Or.inl hvy
          · exact Or.inr ⟨hv.ne', hvy, Or.inl hv⟩
        · rintro (rfl | ⟨h3, -, h4 | h4⟩)
          · exact h.hxy
          · exact h4
          · exact absurd (hone v h4) h3
      rw [this, card_insert_of_notMem (by rw [mem_Ne]; tauto)]
      omega
    obtain ⟨h3, h4⟩ := add h.hxy h.adj hs (by omega) hone (by
      intro a hxa w haw
      by_cases hay : a = y
      · exact hone w (hay ▸ haw)
      · exact hx a hxa hay w haw) hd
    exact ⟨_, h3, h4, hAs⟩
  · have hd : #(nb G y) = s := by
      have : nb G y = insert x (Ne G x y) := by
        ext v
        rw [mem_nb, mem_insert, mem_Ne]
        constructor
        · intro hv
          by_cases hvy : v = x
          · exact Or.inl hvy
          · exact Or.inr ⟨hvy, hv.ne', Or.inr hv⟩
        · rintro (rfl | ⟨-, h3, h4 | h4⟩)
          · exact h.hxy.symm
          · exact absurd (hone v h4) h3
          · exact h4
      rw [this, card_insert_of_notMem (by rw [mem_Ne]; tauto)]
      omega
    obtain ⟨h3, h4⟩ := add h.hxy.symm h.symm.adj hs (by omega) hone (by
      intro a hya w haw
      by_cases hax : a = x
      · exact hone w (hax ▸ haw)
      · exact hy a hya hax w haw) hd
    exact ⟨_, h3, h4, hAs⟩

end Sep

end NoCommon

/-! ### All neighbours are common neighbours -/

omit [Fintype α] in
/-- If every set that meets all edges of the contracted graph has at least `n` elements, then every
neighbour of `x` is a neighbour of `y`. -/
lemma tau_case (h : PropPi G (n + 1)) (hxy : G.Adj x y)
    (hcov : ∀ D : Finset α, (∀ u v, (contr G x y).Adj u v → u ∈ D ∨ v ∈ D) → n ≤ #D)
    {a : α} (hxa : G.Adj x a) (hay : a ≠ y) : G.Adj y a := by
  by_contra hya
  obtain ⟨B, hxB, haB, hc, hB⟩ := h x a hxa
  have hyB : y ∈ B := (hB x y hxy (edge_ne (Or.inr hay.symm) (Or.inl hxa.ne))).resolve_left hxB
  have h1 := hcov (B.erase y) (by
    intro u v huv
    have h2 := hB u v huv.1 (sym2_ne (fun e1 e2 => hya (e2 ▸ huv.2.2.2.1 e1))
      (fun e1 e2 => hya (e1 ▸ huv.2.2.2.2 e2)))
    exact h2.imp (fun h3 => mem_erase.2 ⟨huv.2.1, h3⟩) (fun h3 => mem_erase.2 ⟨huv.2.2.1, h3⟩))
  have h2 := card_erase_add_one hyB
  omega

lemma tau_common (h : PropPi G (n + 1)) (hxy : G.Adj x y)
    (hcov : ∀ D : Finset α, (∀ u v, (contr G x y).Adj u v → u ∈ D ∨ v ∈ D) → n ≤ #D) :
    ∀ v ∈ Ne G x y, G.Adj x v ∧ G.Adj y v := by
  intro v hv
  obtain ⟨h1, h2, h3 | h3⟩ := mem_Ne.1 hv
  · exact ⟨h3, tau_case h hxy hcov h3 h2⟩
  · refine ⟨(sw_y h1 h2).1 (tau_case (sw_prop h x y) (sw_xy hxy) ?_ ((sw_x h1 h2).2 h3) h2), h3⟩
    rw [sw_contr hxy]; exact hcov

lemma centre_common (h : PropPi G (n + 1)) (hxy : G.Adj x y) (hs : IsStars (contr G x y) A s)
    (h1 : 1 ≤ s) (hk : n + 1 = #A + s) (hx : x ∈ A) :
    ∀ v ∈ Ne G x y, G.Adj x v ∧ G.Adj y v := by
  intro v hv
  obtain ⟨h2, h3, h4 | h4⟩ := mem_Ne.1 hv
  · exact ⟨h4, centre_case h hxy hs h1 hk hx h4 h3⟩
  · refine ⟨(sw_y h2 h3).1 (centre_case (sw_prop h x y) (sw_xy hxy) (A := A) (s := s) ?_ h1 hk hx
      ((sw_x h2 h3).2 h4) h3), h4⟩
    rw [sw_contr hxy]; exact hs

lemma leafvertex_common (h : PropPi G (n + 1)) (hxy : G.Adj x y)
    (hs : IsStars (contr G x y) A s) (h2 : 2 ≤ s) (hk : n + 1 = #A + s) {c₁ : α} (hc₁ : c₁ ∈ A)
    (hx : (contr G x y).Adj c₁ x) :
    ∀ v ∈ Ne G x y, v = c₁ ∨ (contr G x y).Adj c₁ v := by
  intro v hv
  by_cases hvc : v = c₁
  · exact Or.inl hvc
  right
  obtain ⟨h3, h4, h5 | h5⟩ := mem_Ne.1 hv
  · exact leafvertex_case h hxy hs h2 hk hc₁ hx h5 h4 hvc
  · have := leafvertex_case (sw_prop h x y) (sw_xy hxy) (A := A) (s := s)
      (by rw [sw_contr hxy]; exact hs) h2 hk hc₁ (by rw [sw_contr hxy]; exact hx)
      ((sw_x h3 h4).2 h5) h4 hvc
    rwa [sw_contr hxy] at this

lemma eps_le (G : SimpleGraph α) (x y : α) : eps G x y ≤ 1 := by
  unfold eps; split_ifs <;> simp

lemma eps_zero {w : α} (h1 : G.Adj x w) (h2 : G.Adj y w) : eps G x y = 0 := by
  unfold eps; exact ite_eq_left ⟨w, h1, h2⟩

lemma eps_one (h : ∀ w, G.Adj x w → ¬ G.Adj y w) : eps G x y = 1 := by
  unfold eps; exact ite_eq_right fun ⟨w, h1, h2⟩ => h w h1 h2

lemma pend_sub : pend G x y ⊆ Ne G x y := by
  intro v hv
  obtain ⟨h1, h2, h3⟩ := mem_pend.1 hv
  exact mem_Ne.2 ⟨h1, h2, h3.imp (fun h => ((h x).2 rfl).symm) fun h => ((h y).2 rfl).symm⟩

lemma pend_empty (hxy : G.Adj x y) (h : ∀ v ∈ Ne G x y, G.Adj x v ∧ G.Adj y v) :
    pend G x y = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro v hv
  obtain ⟨h1, h2⟩ := h v (pend_sub hv)
  obtain ⟨-, -, h3 | h3⟩ := mem_pend.1 hv
  · exact hxy.ne (leaf_ne h3 h2.symm).symm
  · exact hxy.ne (leaf_ne h3 h1.symm)

lemma Ne_sub_nb (hxy : G.Adj x y) (h : ∀ v ∈ Ne G x y, G.Adj x v ∧ G.Adj y v) :
    Ne G x y ⊆ nb (contr G x y) x := by
  intro v hv
  obtain ⟨h1, h2⟩ := h v hv
  exact mem_nb.2 ⟨h1, hxy.ne, h2.ne', fun _ => h2, fun e => absurd e h1.ne'⟩

/-! ### Single edges and complete graphs -/

lemma compl_star (h : IsCompl G) (hV : #(verts G) = 2) : ∃ a, IsStars G {a} 1 := by
  obtain ⟨a, b, hab, hV⟩ := card_eq_two.1 hV
  have ha : a ∈ verts G := by rw [hV]; simp
  have hb : b ∈ verts G := by rw [hV]; simp
  have hadj := h a ha b hb hab
  have key : ∀ u v, G.Adj u v → (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
    intro u v huv
    have h1 : u ∈ verts G := mem_verts.2 ⟨v, huv⟩
    have h2 : v ∈ verts G := mem_verts.2 ⟨u, huv.symm⟩
    rw [hV, mem_insert, mem_singleton] at h1 h2
    have := huv.ne
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp_all
  refine ⟨a, ⟨fun u v huv => ?_, fun c hc v hv => ?_, fun c hc => ?_⟩⟩
  · rcases key u v huv with h1 | h1 <;> simp [h1]
  · have hc := mem_singleton.1 hc
    subst hc
    refine ⟨fun h1 => hv.ne (mem_singleton.1 h1).symm, fun w hw => ?_⟩
    rcases key _ v hv with h1 | h1
    · rcases key v w hw with h2 | h2
      · exact absurd (h2.1.symm.trans h1.2) hab
      · exact h2.2
    · exact absurd h1.1 hab
  · have hc := mem_singleton.1 hc
    subst hc
    rw [card_eq_one]
    refine ⟨b, ?_⟩
    ext v
    rw [mem_nb, mem_singleton]
    constructor
    · intro hv
      rcases key _ v hv with h1 | h1
      · exact h1.2
      · exact absurd h1.1 hab
    · rintro rfl; exact hadj

lemma star_compl (h : IsStars G A 1) (hA : #A = 1) : IsCompl G ∧ #(verts G) = 2 := by
  obtain ⟨a, rfl⟩ := card_eq_one.1 hA
  have ha := mem_singleton_self a
  obtain ⟨b, hb⟩ := card_eq_one.1 (h.deg a ha)
  have hab : G.Adj a b := mem_nb.1 (by rw [hb]; simp)
  have key : ∀ v, G.Adj a v → v = b := fun v hv => by
    have := mem_nb.2 hv; rwa [hb, mem_singleton] at this
  have hV : verts G = {a, b} := by
    ext v
    rw [mem_verts, mem_insert, mem_singleton]
    constructor
    · rintro ⟨w, hw⟩
      rcases h.edge v w hw with h1 | h1
      · exact Or.inl (mem_singleton.1 h1)
      · rw [mem_singleton.1 h1] at hw; exact Or.inr (key v hw.symm)
    · rintro (rfl | rfl)
      · exact ⟨b, hab⟩
      · exact ⟨a, hab.symm⟩
  refine ⟨?_, by rw [hV]; exact card_pair hab.ne⟩
  intro u hu v hv huv
  rw [hV, mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl huv
  · exact hab
  · exact hab.symm
  · exact absurd rfl huv

lemma compl_cover (h : IsCompl G) (hV : #(verts G) = n + 1) {D : Finset α}
    (hD : ∀ u v, G.Adj u v → u ∈ D ∨ v ∈ D) : n ≤ #D := by
  have h1 : #(verts G \ D) ≤ 1 := by
    rw [card_le_one]
    intro u hu v hv
    by_contra huv
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hu
    obtain ⟨h3, h4⟩ := mem_sdiff.1 hv
    rcases hD u v (h u h1 v h3 huv) with h5 | h5
    · exact h2 h5
    · exact h4 h5
  have h2 := le_card_sdiff D (verts G)
  omega

/-! ### The cycle with five vertices -/

omit [Fintype α] in
lemma c5_cover (h : IsC5 G) {D : Finset α} (hD : ∀ u v, G.Adj u v → u ∈ D ∨ v ∈ D) :
    3 ≤ #D := by
  obtain ⟨f, hf, hadj⟩ := h
  have key : ∀ s : Finset (Fin 5), (∀ i, i ∈ s ∨ i + 1 ∈ s) → 3 ≤ #s := by decide
  have h1 := key (univ.filter fun i => f i ∈ D) (by
    intro i
    simp only [mem_filter, mem_univ, true_and]
    exact hD _ _ ((hadj _ _).2 ⟨i, Or.inl ⟨rfl, rfl⟩⟩))
  refine h1.trans (card_le_card_of_injOn f ?_ hf.injOn)
  intro i hi
  exact (mem_filter.1 (mem_coe.1 hi)).2

lemma c5_deg (h : IsC5 G) (x : α) : #(nb G x) ≤ 2 := by
  obtain ⟨f, hf, hadj⟩ := h
  by_cases hx : ∃ i, x = f i
  · obtain ⟨i, rfl⟩ := hx
    refine (card_le_card (t := {f (i + 1), f (i - 1)}) ?_).trans card_le_two
    intro v hv
    obtain ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (hadj _ _).1 (mem_nb.1 hv)
    · rw [h2, hf h1]; simp
    · rw [h1, hf h2]; simp
  · have : nb G x = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨j, ⟨h1, -⟩ | ⟨-, h1⟩⟩ := (hadj _ _).1 (mem_nb.1 hv)
      · exact hx ⟨j, h1⟩
      · exact hx ⟨_, h1⟩
    rw [this]; simp

/-- A graph without triangles on five vertices in which all degrees are `2`. -/
lemma c5_of_regular (hV : #(verts G) = 5) (hdeg : ∀ v ∈ verts G, #(nb G v) = 2)
    (tri : ∀ x y w, G.Adj x y → G.Adj x w → ¬ G.Adj y w) : IsC5 G := by
  have other : ∀ v p, G.Adj v p → ∃ q, q ≠ p ∧ G.Adj v q ∧ ∀ w, G.Adj v w → w = p ∨ w = q := by
    intro v p hvp
    obtain ⟨q, hq⟩ := card_eq_one.1 (by
      rw [card_erase_of_mem (mem_nb.2 hvp), hdeg v (mem_verts.2 ⟨p, hvp⟩)] :
        #((nb G v).erase p) = 1)
    have h1 : q ∈ (nb G v).erase p := by rw [hq]; simp
    obtain ⟨h2, h3⟩ := mem_erase.1 h1
    refine ⟨q, h2, mem_nb.1 h3, fun w hw => ?_⟩
    by_contra hcon
    push Not at hcon
    have : w ∈ (nb G v).erase p := mem_erase.2 ⟨hcon.1, mem_nb.2 hw⟩
    rw [hq, mem_singleton] at this
    exact hcon.2 this
  obtain ⟨a, ha⟩ := card_pos.1 (by omega : 0 < #(verts G))
  obtain ⟨b, hab⟩ := mem_verts.1 ha
  obtain ⟨e, heb, hae, hna⟩ := other a b hab
  obtain ⟨c, hca, hbc, hnb⟩ := other b a hab.symm
  obtain ⟨d, hdb, hcd, hnc⟩ := other c b hbc.symm
  obtain ⟨d', hd'a, hed', hne⟩ := other e a hae.symm
  have hce : c ≠ e := by rintro rfl; exact tri a b c hab hae hbc
  have hda : d ≠ a := by
    rintro rfl
    rcases hna c hcd.symm with h | h
    · exact hbc.ne h.symm
    · exact hce h
  have hde : d ≠ e := by
    rintro rfl
    -- then `a b c e` is a cycle, and the fifth vertex has no neighbours
    have hd' : d' = c := by
      rcases hne c hcd.symm with h | h
      · exact absurd h hca
      · exact h.symm
    subst hd'
    have h4 : #({a, b, d', d} : Finset α) ≤ 4 := card_le_four
    obtain ⟨f, hf, hf'⟩ := exists_mem_notMem_of_card_lt_card
      (by omega : #({a, b, d', d} : Finset α) < #(verts G))
    simp only [mem_insert, mem_singleton, not_or] at hf'
    have hsub : nb G f ⊆ (verts G \ {a, b, d', d}).erase f := by
      intro w hw
      have hw := mem_nb.1 hw
      refine mem_erase.2 ⟨hw.ne', mem_sdiff.2 ⟨mem_verts.2 ⟨f, hw.symm⟩, ?_⟩⟩
      simp only [mem_insert, mem_singleton, not_or]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
      · rcases hna f hw.symm with h | h <;> tauto
      · rcases hnb f hw.symm with h | h <;> tauto
      · rcases hnc f hw.symm with h | h <;> tauto
      · rcases hne f hw.symm with h | h <;> tauto
    have h5 : #({a, b, d', d} : Finset α) = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hcd.ne]
      · simp only [mem_insert, mem_singleton, not_or]; exact ⟨hbc.ne, heb.symm⟩
      · simp only [mem_insert, mem_singleton, not_or]; exact ⟨hab.ne, hca.symm, hae.ne⟩
    have h6 : ({a, b, d', d} : Finset α) ⊆ verts G := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact ha
      · exact mem_verts.2 ⟨_, hab.symm⟩
      · exact mem_verts.2 ⟨_, hbc.symm⟩
      · exact mem_verts.2 ⟨_, hae.symm⟩
    have h7 := card_le_card hsub
    have h8 := card_erase_add_one (mem_sdiff.2 ⟨hf, by simp [hf']⟩ : f ∈ verts G \ {a, b, d', d})
    rw [card_sdiff_of_subset h6, h5, hV] at h8
    rw [hdeg f hf] at h7
    omega
  have h5 : #({a, b, c, d, e} : Finset α) = 5 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_pair hde]
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨hcd.ne, hce⟩
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨hbc.ne, hdb.symm, heb.symm⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hab.ne, hca.symm, hda.symm, hae.ne⟩
  have hEq : ({a, b, c, d, e} : Finset α) = verts G := by
    refine eq_of_subset_of_card_le ?_ (by omega)
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact ha
    · exact mem_verts.2 ⟨_, hab.symm⟩
    · exact mem_verts.2 ⟨_, hbc.symm⟩
    · exact mem_verts.2 ⟨_, hcd.symm⟩
    · exact mem_verts.2 ⟨_, hae.symm⟩
  have hdd : G.Adj d e ∧ ∀ w, G.Adj d w → w = c ∨ w = e := by
    obtain ⟨q, hqc, hdq, hnd⟩ := other d c hcd.symm
    have hq : q ∈ verts G := mem_verts.2 ⟨d, hdq.symm⟩
    rw [← hEq] at hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · rcases hna d hdq.symm with h | h
      · exact absurd h hdb
      · exact absurd h hde
    · rcases hnb d hdq.symm with h | h
      · exact absurd h hda
      · exact absurd h hcd.ne'
    · exact absurd rfl hqc
    · exact absurd rfl hdq.ne
    · exact ⟨hdq, hnd⟩
  have hd' : d' = d := by
    rcases hne d hdd.1.symm with h | h
    · exact absurd h hda
    · exact h.symm
  subst hd'
  refine ⟨![a, b, c, d', e], ?_, ?_⟩
  · have := hab.ne; have := hae.ne; have := hbc.ne; have := hcd.ne
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro u v
    constructor
    · intro huv
      have hu : u ∈ verts G := mem_verts.2 ⟨v, huv⟩
      rw [← hEq] at hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl
      · rcases hna v huv with rfl | rfl
        · exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨4, Or.inr ⟨rfl, rfl⟩⟩
      · rcases hnb v huv with rfl | rfl
        · exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
        · exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
      · rcases hnc v huv with rfl | rfl
        · exact ⟨1, Or.inr ⟨rfl, rfl⟩⟩
        · exact ⟨2, Or.inl ⟨rfl, rfl⟩⟩
      · rcases hdd.2 v huv with rfl | rfl
        · exact ⟨2, Or.inr ⟨rfl, rfl⟩⟩
        · exact ⟨3, Or.inl ⟨rfl, rfl⟩⟩
      · rcases hne v huv with rfl | rfl
        · exact ⟨4, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨3, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · fin_cases i
        exacts [hab, hbc, hcd, hdd.1, hae.symm]
      · fin_cases i
        exacts [hab.symm, hbc.symm, hcd.symm, hdd.1.symm, hae]

/-- Equality for graphs with at most `T + 1` vertices. -/
lemma small_ext {T : ℕ} (hV : #(verts G) ≤ T + 1)
    (hEq : 2 * (#G.edgeFinset + #(verts G)) = (T + 2) * (T + 1)) :
    IsCompl G ∧ #(verts G) = T + 1 := by
  have hdeg : ∀ v ∈ verts G, #(nb G v) ≤ #(verts G) - 1 := by
    intro v hv
    rw [← card_erase_of_mem hv]
    refine card_le_card fun w hw => ?_
    have hw := mem_nb.1 hw
    exact mem_erase.2 ⟨hw.ne', mem_verts.2 ⟨v, hw.symm⟩⟩
  have h1 := sum_le_card_nsmul _ _ _ hdeg
  have h2 := sum_nb G
  have hpos : 0 < #(verts G) := by
    by_contra h0
    have h0 : #(verts G) = 0 := by omega
    rw [card_eq_zero.1 h0, sum_empty] at h2
    have h3 : #G.edgeFinset = 0 := by omega
    rw [h0, h3] at hEq
    simp at hEq
  rw [h2, smul_eq_mul] at h1
  obtain ⟨n, hn⟩ : ∃ n, #(verts G) = n + 1 := ⟨#(verts G) - 1, by omega⟩
  have hnT : n = T := by
    rw [hn] at h1 hV hEq
    simp only [Nat.add_sub_cancel] at h1
    by_contra hne
    have hlt : n + 1 ≤ T := by omega
    nlinarith [Nat.mul_le_mul hlt hlt]
  subst hnT
  refine ⟨?_, hn⟩
  have h4 : ∑ v ∈ verts G, #(nb G v) = ∑ _v ∈ verts G, (#(verts G) - 1) := by
    rw [h2, sum_const, smul_eq_mul, hn, Nat.add_sub_cancel]
    rw [hn] at hEq
    nlinarith
  have h5 := (sum_eq_sum_iff_of_le hdeg).1 h4
  intro u hu v hv huv
  have h6 : nb G u = (verts G).erase u := by
    refine eq_of_subset_of_card_le (fun w hw => ?_) ?_
    · have hw := mem_nb.1 hw
      exact mem_erase.2 ⟨hw.ne', mem_verts.2 ⟨u, hw.symm⟩⟩
    · rw [card_erase_of_mem hu, h5 u hu]
  exact mem_nb.1 (h6 ▸ mem_erase.2 ⟨huv.symm, hv⟩)

lemma verts_empty (hE : ¬ ∃ x y, G.Adj x y) : #G.edgeFinset + #(verts G) = 0 := by
  have h1 : verts G = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨w, hw⟩ := mem_verts.1 hv
    exact hE ⟨v, w, hw⟩
  have h2 := sum_nb G
  rw [h1, sum_empty] at h2
  rw [h1, card_empty]
  omega

end Stars

/-! ### The theorem -/

section Final

variable {G : SimpleGraph α}

/-- The list of the graphs with equality. -/
def Ext (G : SimpleGraph α) (T : ℕ) : Prop :=
  (IsCompl G ∧ #(verts G) = T + 1) ∨ (T = 3 ∧ IsC5 G) ∨
    ∃ A s, IsStars G A s ∧ 1 ≤ s ∧ s ≤ #A ∧ #A ≤ s + 1 ∧ T + 1 = #A + s

lemma ext_one (h : PropPi G 1) (hEq : #G.edgeFinset + #(verts G) = 3) : Ext G 1 := by
  have hE : ∃ x y, G.Adj x y := by
    by_contra hE
    have := verts_empty hE
    omega
  obtain ⟨x, y, hxy⟩ := hE
  obtain ⟨B, -, -, hc, hB⟩ := h x y hxy
  have hB0 : B = ∅ := card_eq_zero.1 (by omega)
  subst hB0
  have key : ∀ u v, G.Adj u v → s(u, v) = s(x, y) := by
    intro u v huv
    by_contra hne
    rcases hB u v huv hne with h1 | h1 <;> exact notMem_empty _ h1
  have hV : verts G = {x, y} := by
    ext v
    rw [mem_verts, mem_insert, mem_singleton]
    constructor
    · rintro ⟨w, hw⟩
      rcases Sym2.eq_iff.1 (key v w hw) with h1 | h1
      · exact Or.inl h1.1
      · exact Or.inr h1.1
    · rintro (rfl | rfl)
      · exact ⟨_, hxy⟩
      · exact ⟨_, hxy.symm⟩
  refine Or.inl ⟨?_, by rw [hV]; exact card_pair hxy.ne⟩
  intro u hu v hv huv
  rw [hV, mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl huv
  · exact hxy
  · exact hxy.symm
  · exact absurd rfl huv

/-- The case in which the contraction step fails for every edge. -/
lemma ext_irr {T : ℕ} (hT : 2 ≤ T) (h : PropPi G T)
    (irr : ∀ x y, G.Adj x y → T ≤ #(Ne G x y) + #(pend G x y) + eps G x y)
    (hEq : #G.edgeFinset + #(verts G) = (T + 2).choose 2) : Ext G T := by
  have hbin := choose_two_mul T
  by_cases hl : ∃ l x, Lf G l x
  · obtain ⟨l, x, hlx⟩ := hl
    obtain ⟨G', A, h1, h2, h3, h4, h5, h6⟩ := leaf_case hT h irr hlx
    have h7 := graph_bound_verts (T - 1) G' h1
    obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
    have h8 := choose_two_mul n
    rw [Nat.add_sub_cancel] at h7
    have h9 : 2 * #A = n + 1 + 1 := by nlinarith
    refine Or.inr (Or.inr ⟨A, #A, ⟨h4, ?_, ?_⟩, by omega, le_rfl, by omega, by omega⟩)
    · intro c hc v hv
      refine ⟨fun hvA => h5 c hc v hvA hv, ?_⟩
      have hsub : (univ.filter fun l => Lf G l c) ⊆ nb G c := fun l hl =>
        mem_nb.2 (((mem_filter.1 hl).2 c).2 rfl).symm
      have h10 := h6 c hc
      have h11 := eq_of_subset_of_card_le hsub (by omega)
      have h12 : v ∈ univ.filter fun l => Lf G l c := h11 ▸ mem_nb.2 hv
      exact fun w hw => leaf_ne (mem_filter.1 h12).2 hw
    · intro c hc
      have hsub : (univ.filter fun l => Lf G l c) ⊆ nb G c := fun l hl =>
        mem_nb.2 (((mem_filter.1 hl).2 c).2 rfl).symm
      have h10 := h6 c hc
      have h11 := card_le_card hsub
      omega
  · push Not at hl
    have hE : ∃ x y, G.Adj x y := by
      by_contra hE
      rw [verts_empty hE] at hEq
      rw [← hEq] at hbin
      simp at hbin
    obtain ⟨tri, hV | ⟨d, hd1, hdT, hdeg, hV⟩⟩ := noleaf_struct h irr hl hE
    · exfalso
      obtain ⟨h1, h2⟩ := small_ext hV (by rw [hEq, hbin])
      obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.1 (by omega : 2 < #(verts G))
      exact tri a b c (h1 a ha b hb hab) (h1 a ha c hc hac) (h1 b hb c hc hbc)
    · have h1 := sum_nb G
      rw [sum_congr rfl hdeg, sum_const, smul_eq_mul] at h1
      rw [← hEq] at hbin
      have hd : d = 2 := by
        by_contra hne
        obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
        obtain rfl : T = 2 * k + 5 := by omega
        have hm := Nat.mul_le_mul_right (k + 5) hV
        nlinarith
      subst hd
      obtain rfl : T = 3 := by omega
      exact Or.inr (Or.inl ⟨rfl, c5_of_regular (by omega) hdeg tri⟩)

/-- If all neighbours of `x` and `y` are common neighbours and there is one, then the contraction
loses exactly `#(Ne G x y)`, and this is the degree of the new vertex. -/
lemma common_count {n : ℕ} {x y : α} (hxy : G.Adj x y)
    (hall : ∀ v ∈ Ne G x y, G.Adj x v ∧ G.Adj y v)
    (ht : #(Ne G x y) + #(pend G x y) + eps G x y = n) :
    (Ne G x y = ∅ ∧ n = 1) ∨ (#(Ne G x y) = n ∧ Ne G x y ⊆ nb (contr G x y) x ∧
      #(pend G x y) = 0 ∧ eps G x y = 0 ∧ (Ne G x y).Nonempty) := by
  have hp := pend_empty hxy hall
  rw [hp, card_empty] at ht
  rcases (Ne G x y).eq_empty_or_nonempty with h0 | ⟨w, hw⟩
  · left
    refine ⟨h0, ?_⟩
    have : eps G x y = 1 := by
      refine eps_one fun w h1 h2 => ?_
      have : w ∈ Ne G x y := mem_Ne.2 ⟨h1.ne', h2.ne', Or.inl h1⟩
      rw [h0] at this
      exact notMem_empty _ this
    rw [h0, card_empty] at ht
    omega
  · right
    obtain ⟨h1, h2⟩ := hall w hw
    have he := eps_zero h1 h2
    exact ⟨by omega, Ne_sub_nb hxy hall, by rw [hp, card_empty], he, w, hw⟩

/-- The contracted graph is complete. -/
lemma ext_compl {n : ℕ} {x y : α} (h : PropPi G (n + 1)) (hxy : G.Adj x y)
    (hc : IsCompl (contr G x y)) (hV : #(verts (contr G x y)) = n + 1)
    (ht : #(Ne G x y) + #(pend G x y) + eps G x y = n)
    (hVG : #(verts G) = #(verts (contr G x y)) + (1 + #(pend G x y) + eps G x y)) :
    Ext G (n + 1) := by
  have hall := tau_common h hxy fun D hD => compl_cover hc hV hD
  rcases common_count hxy hall ht with ⟨h0, rfl⟩ | ⟨h1, h2, h3, h4, w, hw⟩
  · -- two disjoint edges
    have hno : ∀ v, (G.Adj x v → v = y) ∧ (G.Adj y v → v = x) := by
      intro v
      constructor <;> intro hv <;> by_contra hne
      · have : v ∈ Ne G x y := mem_Ne.2 ⟨hv.ne', hne, Or.inl hv⟩
        rw [h0] at this; exact notMem_empty _ this
      · have : v ∈ Ne G x y := mem_Ne.2 ⟨hne, hv.ne', Or.inr hv⟩
        rw [h0] at this; exact notMem_empty _ this
    obtain ⟨a, ha⟩ := compl_star hc hV
    have hadj : ∀ u v, (contr G x y).Adj u v ↔
        G.Adj u v ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y := by
      intro u v
      rw [contr_adj]
      constructor
      · rintro ⟨h5, h6, h7, h8, h9⟩
        refine ⟨h5, ?_, h6, ?_, h7⟩
        · rintro rfl
          exact h7 ((hno v).1 h5)
        · rintro rfl
          exact h6 ((hno u).1 h5.symm)
      · rintro ⟨h5, h6, h7, h8, h9⟩
        exact ⟨h5, h7, h9, fun h => absurd h h6, fun h => absurd h h8⟩
    obtain ⟨h5, h6⟩ := Sep.add hxy hadj ha le_rfl (fun b hb => (hno b).2 hb)
      (fun b hb v hv => by
        have := (hno b).1 hb
        subst this
        exact (hno v).2 hv) (by
        rw [card_eq_one]
        refine ⟨y, ?_⟩
        ext v
        rw [mem_nb, mem_singleton]
        exact ⟨fun hv => (hno v).1 hv, fun hv => hv ▸ hxy⟩)
    rw [card_singleton] at h6
    exact Or.inr (Or.inr ⟨_, 1, h5, le_rfl, by omega, by omega, by omega⟩)
  · -- a complete graph
    left
    refine ⟨?_, by omega⟩
    have hx : x ∈ verts (contr G x y) := mem_verts.2 ⟨w, mem_nb.1 (h2 hw)⟩
    have hNe : Ne G x y = (verts (contr G x y)).erase x := by
      refine eq_of_subset_of_card_le (fun v hv => ?_) ?_
      · have := mem_nb.1 (h2 hv)
        exact mem_erase.2 ⟨this.ne', mem_verts.2 ⟨x, this.symm⟩⟩
      · rw [card_erase_of_mem hx]; omega
    have hv' : ∀ v ∈ verts G, v ≠ y → v ∈ verts (contr G x y) := by
      intro v hv hvy
      by_cases hvx : v = x
      · exact hvx ▸ hx
      by_cases hvN : v ∈ Ne G x y
      · rw [hNe] at hvN; exact (mem_erase.1 hvN).2
      obtain ⟨u, hu⟩ := mem_verts.1 hv
      rw [mem_Ne] at hvN
      refine mem_verts.2 ⟨u, hu, hvy, ?_, fun h => absurd h hvx, ?_⟩
      · rintro rfl; exact hvN ⟨hvx, hvy, Or.inr hu.symm⟩
      · rintro rfl; exact absurd ⟨hvx, hvy, Or.inl hu.symm⟩ hvN
    have hyv : ∀ v ∈ verts G, v ≠ y → G.Adj y v := by
      intro v hv hvy
      by_cases hvx : v = x
      · exact hvx ▸ hxy.symm
      · exact (hall v (hNe ▸ mem_erase.2 ⟨hvx, hv' v hv hvy⟩)).2
    intro u hu v hv huv
    by_cases huy : u = y
    · subst huy; exact hyv v hv huv.symm
    by_cases hvy : v = y
    · subst hvy; exact (hyv u hu huv).symm
    exact (hc u (hv' u hu huy) v (hv' v hv hvy) huv).1

/-- The contracted graph is a union of at least two stars. -/
lemma ext_stars {n s : ℕ} {x y : α} {A : Finset α} (h : PropPi G (n + 1)) (hxy : G.Adj x y)
    (hs : IsStars (contr G x y) A s) (h1 : 1 ≤ s) (h2 : s ≤ #A) (h3 : #A ≤ s + 1)
    (hA : #A ≠ 1) (hk : n + 1 = #A + s)
    (ht : #(Ne G x y) + #(pend G x y) + eps G x y = n) : Ext G (n + 1) := by
  by_cases hs1 : s = 1
  · -- two disjoint edges: impossible
    exfalso
    subst hs1
    have hall := tau_common h hxy fun D hD => (by omega : n ≤ #A).trans (hs.cover le_rfl hD)
    rcases common_count hxy hall ht with ⟨-, h4⟩ | ⟨h4, h5, -⟩
    · omega
    · have h6 := card_le_card h5
      have h7 : #(nb (contr G x y) x) ≤ 1 := by
        by_cases hx : x ∈ A
        · exact (hs.deg x hx).le
        · rw [card_le_one]
          intro u hu v hv
          have hu := mem_nb.1 hu
          have hv := mem_nb.1 hv
          exact ((hs.leaf v ((hs.edge x v hv).resolve_left hx) x hv.symm).2 u hu)
      omega
  by_cases hx : x ∈ A
  · exfalso
    have hall := centre_common h hxy hs h1 hk hx
    rcases common_count hxy hall ht with ⟨-, h4⟩ | ⟨h4, h5, -⟩
    · omega
    · have h6 := card_le_card h5
      rw [hs.deg x hx] at h6
      omega
  by_cases hx' : ∃ c, (contr G x y).Adj c x
  · exfalso
    obtain ⟨c, hc⟩ := hx'
    have hcA : c ∈ A := (hs.edge c x hc).resolve_right hx
    have hN := leafvertex_common h hxy hs (by omega) hk hcA hc
    have hcxy : G.Adj x c ∧ G.Adj y c := ⟨hc.1.symm, hc.2.2.2.2 rfl⟩
    have he := eps_zero hcxy.1 hcxy.2
    have hp : pend G x y = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨hvx, hvy, hv'⟩ := mem_pend.1 hv
      rcases hN v (pend_sub hv) with rfl | h4
      · rcases hv' with h5 | h5
        · exact hxy.ne (leaf_ne h5 hcxy.2.symm).symm
        · exact hxy.ne (leaf_ne h5 hcxy.1.symm)
      · rcases hv' with h5 | h5
        · exact hc.1.ne (leaf_ne h5 h4.1.symm)
        · exact hc.2.1 (leaf_ne h5 h4.1.symm)
    have hsub : Ne G x y ⊆ insert c ((nb (contr G x y) c).erase x) := by
      intro v hv
      rcases hN v hv with rfl | h4
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_erase.2 ⟨(mem_Ne.1 hv).1, mem_nb.2 h4⟩)
    have h4 := (card_le_card hsub).trans (card_insert_le _ _)
    have h5 := card_erase_add_one (mem_nb.2 hc)
    rw [hs.deg c hcA] at h5
    rw [hp, card_empty] at ht
    omega
  · -- `x` is not in the contracted graph
    push Not at hx'
    have hno : ∀ w, G.Adj x w → ¬ G.Adj y w := fun w h4 h5 =>
      hx' w ⟨h4.symm, h5.ne', hxy.ne, fun e => absurd e h4.ne', fun _ => h5⟩
    have hadj : ∀ u v, (contr G x y).Adj u v ↔
        G.Adj u v ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y := by
      intro u v
      constructor
      · intro huv
        refine ⟨huv.1, ?_, huv.2.1, ?_, huv.2.2.1⟩
        · rintro rfl; exact hx' v huv.symm
        · rintro rfl; exact hx' u huv
      · rintro ⟨h5, h6, h7, h8, h9⟩
        exact ⟨h5, h7, h9, fun h => absurd h h6, fun h => absurd h h8⟩
    have hsep : Sep G (contr G x y) x y A s n := ⟨h, hxy, hadj, hno, hs, by omega, h2, hk⟩
    rw [eps_one hno] at ht
    obtain ⟨A', h4, h5, h6⟩ := hsep.stars_succ h3 ht.symm
    exact Or.inr (Or.inr ⟨A', s, h4, h1, by omega, by omega, by omega⟩)

/-- **The graphs with equality.** If a graph with property `Π(T)` has
`|E| + |V| = (T + 2).choose 2`, then it is in the list `Ext`. -/
theorem graph_extremal_verts (T : ℕ) : ∀ G : SimpleGraph α, PropPi G T →
    #G.edgeFinset + #(verts G) = (T + 2).choose 2 → Ext G T := by
  induction T with
  | zero =>
    intro G h hEq
    have hE : ¬ ∃ x y, G.Adj x y := by
      rintro ⟨x, y, hxy⟩
      have := Ne_card h hxy
      omega
    rw [verts_empty hE] at hEq
    exact absurd hEq (by decide)
  | succ n ih =>
    intro G h hEq
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ext_one h (hEq.trans (by decide))
    by_cases irr : ∀ x y, G.Adj x y → n + 1 ≤ #(Ne G x y) + #(pend G x y) + eps G x y
    · exact ext_irr (by omega) h irr hEq
    push Not at irr
    obtain ⟨x, y, hxy, hlt⟩ := irr
    have hs : (n + 1 + 2).choose 2 = (n + 2).choose 2 + (n + 2) := by
      have := choose_two_mul (n + 1)
      have := choose_two_mul n
      nlinarith
    have h1 := graph_bound_verts n _ (contr_prop h hxy)
    have h2 := contr_edges G (x := x) (y := y)
    have h3 := contr_verts G (x := x) (y := y)
    have ht : #(Ne G x y) + #(pend G x y) + eps G x y = n := by omega
    have hVG : #(verts G) = #(verts (contr G x y)) + (1 + #(pend G x y) + eps G x y) := by omega
    rcases ih _ (contr_prop h hxy) (by omega) with ⟨hc, hV⟩ | ⟨rfl, hc⟩ | ⟨A, s, hA, h4, h5, h6, h7⟩
    · exact ext_compl h hxy hc hV ht hVG
    · exfalso
      have hall := tau_common h hxy fun D hD => c5_cover hc hD
      rcases common_count hxy hall ht with ⟨-, h8⟩ | ⟨h8, h9, -⟩
      · omega
      · have h10 := (card_le_card h9).trans (c5_deg hc x)
        omega
    · by_cases hA1 : #A = 1
      · obtain rfl : s = 1 := by omega
        obtain ⟨hc, hV⟩ := star_compl hA hA1
        exact ext_compl h hxy hc (by omega) ht hVG
      · exact ext_stars h hxy hA h4 h5 h6 hA1 h7 ht

end Final

/-! ### Isomorphisms -/

/-- The graph that consists of `k` disjoint stars with `s` leaves each: `(i, none)` is the centre of
the star with number `i`, and the vertices `(i, some j)` are its leaves. -/
def starForest (k s : ℕ) : SimpleGraph (Fin k × Option (Fin s)) where
  Adj u v := u.1 = v.1 ∧ (u.2 = none ∧ v.2 ≠ none ∨ u.2 ≠ none ∧ v.2 = none)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ h => h.2.elim (fun h => h.2 h.1) fun h => h.1 h.2⟩

section Iso

variable {G : SimpleGraph α}

lemma mem_support_iff {v : α} : v ∈ G.support ↔ v ∈ verts G := by
  rw [mem_verts, SimpleGraph.mem_support]

/-- A map whose image contains all non-isolated vertices and that preserves the edges in both
directions gives an isomorphism. -/
lemma iso_of_map {β : Type*} {Δ : SimpleGraph β} (f : β → α) (hf : Function.Injective f)
    (hadj : ∀ u v, G.Adj (f u) (f v) ↔ Δ.Adj u v) (hsupp : ∀ b, f b ∈ verts G)
    (hsurj : ∀ v ∈ verts G, ∃ b, f b = v) : Nonempty (G.induce G.support ≃g Δ) := by
  let e : β ≃ G.support := Equiv.ofBijective (fun b => ⟨f b, mem_support_iff.2 (hsupp b)⟩)
    ⟨fun a b h => hf (Subtype.ext_iff.1 h), fun ⟨v, hv⟩ => by
      obtain ⟨b, hb⟩ := hsurj v (mem_support_iff.1 hv)
      exact ⟨b, Subtype.ext hb⟩⟩
  exact ⟨(⟨e, fun {a b} => hadj a b⟩ : Δ ≃g G.induce G.support).symm⟩

lemma iso_compl {T : ℕ} (h : IsCompl G) (hV : #(verts G) = T + 1) :
    Nonempty (G.induce G.support ≃g (⊤ : SimpleGraph (Fin (T + 1)))) := by
  let e := (verts G).equivFinOfCardEq hV
  refine iso_of_map (fun i => (e.symm i).1) (fun i j hij => e.symm.injective (Subtype.ext hij))
    (fun u v => ?_) (fun b => (e.symm b).2) fun v hv => ⟨e ⟨v, hv⟩, by simp⟩
  rw [SimpleGraph.top_adj]
  constructor
  · rintro huv rfl; exact huv.ne rfl
  · intro huv
    exact h _ (e.symm u).2 _ (e.symm v).2 fun h => huv (e.symm.injective (Subtype.ext h))

lemma iso_c5 (h : IsC5 G) : Nonempty (G.induce G.support ≃g SimpleGraph.cycleGraph 5) := by
  obtain ⟨f, hf, hadj⟩ := h
  refine iso_of_map f hf (fun u v => ?_) (fun b => ?_) fun v hv => ?_
  · rw [hadj, SimpleGraph.cycleGraph_adj]
    constructor
    · rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · right; rw [hf h1, hf h2]; exact add_sub_cancel_left _ _
      · left; rw [hf h1, hf h2]; exact add_sub_cancel_left _ _
    · rintro (h1 | h1)
      · exact ⟨v, Or.inr ⟨rfl, by rw [← h1, add_sub_cancel]⟩⟩
      · exact ⟨u, Or.inl ⟨rfl, by rw [← h1, add_sub_cancel]⟩⟩
  · exact mem_verts.2 ⟨f (b + 1), (hadj _ _).2 ⟨b, Or.inl ⟨rfl, rfl⟩⟩⟩
  · obtain ⟨w, hw⟩ := mem_verts.1 hv
    obtain ⟨i, ⟨h1, -⟩ | ⟨-, h1⟩⟩ := (hadj _ _).1 hw
    · exact ⟨i, h1.symm⟩
    · exact ⟨_, h1.symm⟩

lemma iso_stars {A : Finset α} {s : ℕ} (h : IsStars G A s) (hs : 1 ≤ s) :
    Nonempty (G.induce G.support ≃g starForest #A s) := by
  let e := A.equivFin
  let l : ∀ c : A, nb G c ≃ Fin s := fun c => (nb G c.1).equivFinOfCardEq (h.deg c.1 c.2)
  let f : Fin #A × Option (Fin s) → α := fun p =>
    p.2.elim (e.symm p.1).1 fun j => ((l (e.symm p.1)).symm j).1
  have f0 : ∀ i, f (i, none) = (e.symm i).1 := fun i => rfl
  have f1 : ∀ i j, f (i, some j) = ((l (e.symm i)).symm j).1 := fun i j => rfl
  have hl : ∀ i j, G.Adj (e.symm i).1 ((l (e.symm i)).symm j).1 := fun i j =>
    mem_nb.1 ((l (e.symm i)).symm j).2
  have hmem : ∀ p : Fin #A × Option (Fin s),
      f p = (e.symm p.1).1 ∨ G.Adj (e.symm p.1).1 (f p) := by
    rintro ⟨i, _ | j⟩
    · exact Or.inl rfl
    · exact Or.inr (hl i j)
  have hfst : ∀ p q, f p = f q → p.1 = q.1 := fun p q hpq =>
    e.symm.injective (Subtype.ext (h.unique (e.symm p.1).2 (e.symm q.1).2 (hmem p)
      (hpq ▸ hmem q)))
  have hf : Function.Injective f := by
    rintro ⟨i, a⟩ ⟨i', b⟩ hpq
    obtain rfl : i = i' := hfst _ _ hpq
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · rw [f0, f1] at hpq; exact absurd hpq (hl i b).ne
    · rw [f0, f1] at hpq; exact absurd hpq (hl i a).ne'
    · rw [f1, f1] at hpq
      rw [(l (e.symm i)).symm.injective (Subtype.ext hpq)]
  refine iso_of_map f hf ?_ ?_ ?_
  · rintro ⟨i, a⟩ ⟨i', b⟩
    constructor
    · intro huv
      rcases a with _ | a <;> rcases b with _ | b
      · rw [f0, f0] at huv
        exact absurd (e.symm i').2 (h.leaf _ (e.symm i).2 _ huv).1
      · rw [f0, f1] at huv
        have := (h.leaf _ (e.symm i').2 _ (hl i' b)).2 _ huv.symm
        exact ⟨e.symm.injective (Subtype.ext this), Or.inl ⟨rfl, by simp⟩⟩
      · rw [f0, f1] at huv
        have := (h.leaf _ (e.symm i).2 _ (hl i a)).2 _ huv
        exact ⟨(e.symm.injective (Subtype.ext this)).symm, Or.inr ⟨by simp, rfl⟩⟩
      · rw [f1, f1] at huv
        have h1 := (h.leaf _ (e.symm i).2 _ (hl i a)).2 _ huv
        exact absurd (h1 ▸ (e.symm i).2) (h.leaf _ (e.symm i').2 _ (hl i' b)).1
    · rintro ⟨h1, h2⟩
      obtain rfl : i = i' := h1
      rcases a with _ | a <;> rcases b with _ | b
      · simp at h2
      · exact hl i b
      · exact (hl i a).symm
      · simp at h2
  · rintro ⟨i, _ | j⟩
    · obtain ⟨v, hv⟩ := h.exists_leaf hs (e.symm i).2
      exact mem_verts.2 ⟨v, hv⟩
    · exact mem_verts.2 ⟨_, (hl i j).symm⟩
  · intro v hv
    have key : ∀ c, (hc : c ∈ A) → (v = c ∨ G.Adj c v) → ∃ b, f b = v := by
      rintro c hc (rfl | hcv)
      · exact ⟨(e ⟨v, hc⟩, none), by rw [f0]; simp⟩
      · refine ⟨(e ⟨c, hc⟩, some (l (e.symm (e ⟨c, hc⟩)) ⟨v, mem_nb.2 (by simpa using hcv)⟩)), ?_⟩
        rw [f1]; simp
    obtain ⟨w, hw⟩ := mem_verts.1 hv
    rcases h.edge v w hw with hA | hA
    · exact key v hA (Or.inl rfl)
    · exact key w hA (Or.inr hw.symm)

/-- **The case of equality in the graph bound.** Let `G` be a finite simple graph such that for every
edge `xy` there is a set `B` of at most `T - 1` vertices with `x, y ∉ B` that meets every edge
different from `xy`, and let `|E(G)| + |V(G)| = (T + 2).choose 2`, where `V(G)` is the set of
non-isolated vertices. Then `G`, without its isolated vertices, is the complete graph with `T + 1`
vertices, or `T = 3` and it is the cycle with five vertices, or it consists of `k` disjoint stars with
`s` leaves each, where `T + 1 = k + s` and `s = k` or `s = k - 1`. -/
theorem graph_extremal (G : SimpleGraph α) (T : ℕ)
    (h : ∀ x y, G.Adj x y → ∃ B : Finset α, x ∉ B ∧ y ∉ B ∧ #B + 1 ≤ T ∧
      ∀ u v, G.Adj u v → s(u, v) ≠ s(x, y) → u ∈ B ∨ v ∈ B)
    (hEq : G.edgeSet.ncard + G.support.ncard = (T + 2).choose 2) :
    Nonempty (G.induce G.support ≃g (⊤ : SimpleGraph (Fin (T + 1)))) ∨
      (T = 3 ∧ Nonempty (G.induce G.support ≃g SimpleGraph.cycleGraph 5)) ∨
      ∃ k s, 1 ≤ s ∧ (s = k ∨ s + 1 = k) ∧ T + 1 = k + s ∧
        Nonempty (G.induce G.support ≃g starForest k s) := by
  have h2 : G.edgeSet.ncard = #G.edgeFinset := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have h3 : G.support.ncard = #(verts G) := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    rw [mem_support_iff, mem_coe]
  rw [h2, h3] at hEq
  rcases graph_extremal_verts T G h hEq with ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨A, s, h4, h5, h6, h7, h8⟩
  · exact Or.inl (iso_compl h4 h5)
  · exact Or.inr (Or.inl ⟨h4, iso_c5 h5⟩)
  · exact Or.inr (Or.inr ⟨#A, s, h5, by omega, h8, iso_stars h4 h5⟩)

end Iso

end SP

