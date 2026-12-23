module

public import Mathlib

/-!
# A bound for graphs

`SP.graph_bound`: if for every edge `xy` of a finite graph there is a set of at most `T - 1` vertices
that avoids `x` and `y` and meets every other edge, then `|E| + |V| ≤ (T + 2).choose 2`, where `V` is
the set of non-isolated vertices.
-/

@[expose] public section

namespace SP

open Finset
open scoped Classical

variable {α : Type*} [Fintype α]

/-- The non-isolated vertices of a graph. -/
noncomputable def verts (G : SimpleGraph α) : Finset α := univ.filter fun v => ∃ w, G.Adj v w

/-- The neighbours of a vertex, as a finset. -/
noncomputable def nb (G : SimpleGraph α) (x : α) : Finset α := univ.filter fun v => G.Adj x v

/-- Property `Π(T)`: for every edge `xy` there is a set of at most `T - 1` vertices that avoids
`x` and `y` and meets every edge different from `xy`. -/
def PropPi (G : SimpleGraph α) (T : ℕ) : Prop :=
  ∀ x y, G.Adj x y → ∃ B : Finset α, x ∉ B ∧ y ∉ B ∧ #B + 1 ≤ T ∧
    ∀ u v, G.Adj u v → s(u, v) ≠ s(x, y) → u ∈ B ∨ v ∈ B

/-- The neighbours of the two ends of `xy`, other than `x` and `y`. -/
noncomputable def Ne (G : SimpleGraph α) (x y : α) : Finset α :=
  univ.filter fun v => v ≠ x ∧ v ≠ y ∧ (G.Adj x v ∨ G.Adj y v)

/-- `l` is a leaf whose only neighbour is `x`. -/
def Lf (G : SimpleGraph α) (l x : α) : Prop := ∀ w, G.Adj l w ↔ w = x

/-- Leaves attached to one of the two ends of `xy`, other than `x` and `y`. -/
noncomputable def pend (G : SimpleGraph α) (x y : α) : Finset α :=
  univ.filter fun v => v ≠ x ∧ v ≠ y ∧ (Lf G v x ∨ Lf G v y)

/-- `1` if `x` and `y` have no common neighbour, `0` otherwise. -/
noncomputable def eps (G : SimpleGraph α) (x y : α) : ℕ :=
  if ∃ w, G.Adj x w ∧ G.Adj y w then 0 else 1

@[simp] lemma mem_verts {G : SimpleGraph α} {v : α} : v ∈ verts G ↔ ∃ w, G.Adj v w := by
  simp [verts]

@[simp] lemma mem_nb {G : SimpleGraph α} {x v : α} : v ∈ nb G x ↔ G.Adj x v := by simp [nb]

lemma mem_Ne {G : SimpleGraph α} {x y v : α} :
    v ∈ Ne G x y ↔ v ≠ x ∧ v ≠ y ∧ (G.Adj x v ∨ G.Adj y v) := by simp [Ne]

lemma mem_pend {G : SimpleGraph α} {x y v : α} :
    v ∈ pend G x y ↔ v ≠ x ∧ v ≠ y ∧ (Lf G v x ∨ Lf G v y) := by simp [pend]

omit [Fintype α] in
lemma sym2_ne {u v x y : α} (h1 : u = x → v = y → False) (h2 : u = y → v = x → False) :
    s(u, v) ≠ s(x, y) := by
  intro h
  rcases Sym2.eq_iff.1 h with ⟨a, b⟩ | ⟨a, b⟩
  · exact h1 a b
  · exact h2 a b

lemma sum_nb (G : SimpleGraph α) : ∑ v ∈ verts G, #(nb G v) = 2 * #G.edgeFinset := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  have h : ∀ v, #(nb G v) = G.degree v := by
    intro v
    rw [← G.card_neighborFinset_eq_degree]
    congr 1
    ext w; simp
  rw [← Finset.sum_subset (Finset.subset_univ (verts G))]
  · exact Finset.sum_congr rfl fun v _ => h v
  · intro v _ hv
    rw [← h v, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    exact hv (mem_verts.2 ⟨w, mem_nb.1 hw⟩)

lemma Ne_subset {G : SimpleGraph α} {x y : α} {B : Finset α} (hx : x ∉ B) (hy : y ∉ B)
    (hB : ∀ u v, G.Adj u v → s(u, v) ≠ s(x, y) → u ∈ B ∨ v ∈ B) : Ne G x y ⊆ B := by
  intro v hv
  obtain ⟨h1, h2, h3 | h3⟩ := mem_Ne.1 hv
  · exact (hB x v h3 (sym2_ne (fun _ h => h2 h) (fun _ h => h1 h))).resolve_left hx
  · exact (hB y v h3 (sym2_ne (fun _ h => h2 h) (fun _ h => h1 h))).resolve_left hy

lemma Ne_card {G : SimpleGraph α} {T : ℕ} (h : PropPi G T) {x y : α} (hxy : G.Adj x y) :
    #(Ne G x y) + 1 ≤ T := by
  obtain ⟨B, hx, hy, hc, hB⟩ := h x y hxy
  exact (Nat.add_le_add_right (card_le_card (Ne_subset hx hy hB)) 1).trans hc

/-! ### Contraction -/

/-- The contraction of the edge `xy`: the new vertex is `x`, and it keeps only the common
neighbours of `x` and `y`. -/
def contr (G : SimpleGraph α) (x y : α) : SimpleGraph α where
  Adj u v := G.Adj u v ∧ u ≠ y ∧ v ≠ y ∧ (u = x → G.Adj y v) ∧ (v = x → G.Adj y u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.2, h.2.2.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

omit [Fintype α] in
lemma contr_prop {G : SimpleGraph α} {T : ℕ} (h : PropPi G (T + 1)) {x y : α} (hxy : G.Adj x y) :
    PropPi (contr G x y) T := by
  rintro u v ⟨huv, huy, hvy, hux, hvx⟩
  obtain ⟨B, hu, hv, hc, hB⟩ := h u v huv
  have hm := hB x y hxy (sym2_ne (fun _ h => hvy h.symm) (fun _ h => huy h.symm))
  by_cases hy : y ∈ B
  · refine ⟨B.erase y, by simp [hu], by simp [hv], ?_, ?_⟩
    · rw [card_erase_add_one hy]; omega
    · rintro a b ⟨hab, hay, hby, -, -⟩ hne'
      rcases hB a b hab hne' with h | h
      · exact Or.inl (mem_erase.2 ⟨hay, h⟩)
      · exact Or.inr (mem_erase.2 ⟨hby, h⟩)
  · have hx : x ∈ B := by tauto
    have key : ∀ b, G.Adj y b → b ∈ B := by
      intro b hb
      exact (hB y b hb (sym2_ne (fun h _ => huy h.symm) (fun h _ => hvy h.symm))).resolve_left hy
    refine ⟨B.erase x, by simp [hu], by simp [hv], ?_, ?_⟩
    · rw [card_erase_add_one hx]; omega
    · rintro a b ⟨hab, hay, hby, hax, hbx⟩ hne'
      by_cases ha : a = x
      · have hbx' : b ≠ x := fun h => hab.ne (ha.trans h.symm)
        exact Or.inr (mem_erase.2 ⟨hbx', key b (hax ha)⟩)
      by_cases hb : b = x
      · exact Or.inl (mem_erase.2 ⟨ha, key a (hbx hb)⟩)
      rcases hB a b hab hne' with h | h
      · exact Or.inl (mem_erase.2 ⟨ha, h⟩)
      · exact Or.inr (mem_erase.2 ⟨hb, h⟩)

lemma contr_edges (G : SimpleGraph α) {x y : α} :
    #G.edgeFinset ≤ #(contr G x y).edgeFinset + (#(Ne G x y) + 1) := by
  have hsub : G.edgeFinset ⊆ (contr G x y).edgeFinset ∪
      insert s(x, y) ((Ne G x y).image fun v => if G.Adj y v then s(y, v) else s(x, v)) := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      intro hab
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hab
      by_cases h : (contr G x y).Adj a b
      · refine mem_union_left _ ?_
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact h
      refine mem_union_right _ ?_
      by_cases he : s(a, b) = s(x, y)
      · rw [he]; exact mem_insert_self _ _
      refine mem_insert_of_mem ?_
      have aux : ∀ a b, G.Adj a b → s(a, b) ≠ s(x, y) → (a = y ∨ (a = x ∧ ¬ G.Adj y b)) →
          s(a, b) ∈ (Ne G x y).image fun v => if G.Adj y v then s(y, v) else s(x, v) := by
        rintro a b hab he (rfl | ⟨rfl, hb⟩)
        · refine mem_image.2 ⟨b, mem_Ne.2 ⟨?_, hab.ne', Or.inr hab⟩, by simp [hab]⟩
          rintro rfl; exact he Sym2.eq_swap
        · refine mem_image.2 ⟨b, mem_Ne.2 ⟨hab.ne', ?_, Or.inl hab⟩, by simp [hb]⟩
          rintro rfl; exact he rfl
      have : (a = y ∨ (a = x ∧ ¬ G.Adj y b)) ∨ (b = y ∨ (b = x ∧ ¬ G.Adj y a)) := by
        by_contra hcon
        push Not at hcon
        exact h ⟨hab, hcon.1.1, hcon.2.1, hcon.1.2, hcon.2.2⟩
      rcases this with h1 | h1
      · exact aux a b hab he h1
      · rw [Sym2.eq_swap]
        exact aux b a hab.symm (by rwa [Sym2.eq_swap]) h1
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  refine Nat.add_le_add_left ((card_insert_le _ _).trans ?_) _
  exact Nat.add_le_add_right card_image_le 1

lemma contr_verts (G : SimpleGraph α) {x y : α} :
    #(verts G) ≤ #(verts (contr G x y)) + (1 + #(pend G x y) + eps G x y) := by
  have hsub : verts G ⊆ verts (contr G x y) ∪ ((insert y (pend G x y)) ∪
      (if ∃ w, G.Adj x w ∧ G.Adj y w then ∅ else {x})) := by
    intro v hv
    by_cases h : v ∈ verts (contr G x y)
    · exact mem_union_left _ h
    refine mem_union_right _ ?_
    by_cases hvy : v = y
    · exact mem_union_left _ (by simp [hvy])
    by_cases hvx : v = x
    · refine mem_union_right _ ?_
      subst hvx
      split_ifs with hw
      · obtain ⟨w, h1, h2⟩ := hw
        exact (h (mem_verts.2 ⟨w, h1, hvy, h2.ne', fun _ => h2, fun h => absurd h h1.ne'⟩)).elim
      · simp
    refine mem_union_left _ (mem_insert_of_mem (mem_pend.2 ⟨hvx, hvy, ?_⟩))
    have hno : ∀ w, G.Adj v w → w = y ∨ (w = x ∧ ¬ G.Adj y v) := by
      intro w hw
      by_contra hcon
      push Not at hcon
      exact h (mem_verts.2 ⟨w, hw, hvy, hcon.1, fun h => absurd h hvx, hcon.2⟩)
    obtain ⟨w, hw⟩ := mem_verts.1 hv
    by_cases hy : G.Adj v y
    · refine Or.inr fun w => ⟨fun h => ?_, fun h => h ▸ hy⟩
      rcases hno w h with h | h
      · exact h
      · exact absurd hy.symm h.2
    · refine Or.inl fun w' => ⟨fun h => ?_, fun h => ?_⟩
      · rcases hno w' h with h' | h'
        · exact absurd (h' ▸ h) hy
        · exact h'.1
      · rcases hno w hw with h' | h'
        · exact absurd (h' ▸ hw) hy
        · rw [h, ← h'.1]; exact hw
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  refine Nat.add_le_add_left ((card_union_le _ _).trans ?_) _
  refine Nat.add_le_add ((card_insert_le _ _).trans (by omega)) ?_
  unfold eps
  split_ifs <;> simp

/-! ### Graphs with leaves -/

section Leaves

variable {G : SimpleGraph α} {T : ℕ}

/-- If the contraction step fails for every edge and there is a leaf, then deleting one leaf at
every centre works. Here `A` is the set of the centres, that is, of the neighbours of leaves. -/
lemma leaf_case (hT : 2 ≤ T) (h : PropPi G T)
    (irr : ∀ x y, G.Adj x y → T ≤ #(Ne G x y) + #(pend G x y) + eps G x y)
    {l₀ x₀ : α} (h₀ : Lf G l₀ x₀) :
    ∃ (G' : SimpleGraph α) (A : Finset α), PropPi G' (T - 1) ∧
      #G.edgeFinset + #(verts G) ≤ #G'.edgeFinset + #(verts G') + 2 * #A ∧ 2 * #A ≤ T + 1 ∧
      (∀ u v, G.Adj u v → u ∈ A ∨ v ∈ A) ∧ (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) ∧
      ∀ x ∈ A, T + 1 ≤ #(nb G x) + #(univ.filter fun l => Lf G l x) ∧
        #(nb G x) + #A ≤ T + 1 := by
  have heps : ∀ x y, eps G x y ≤ 1 := by intro x y; unfold eps; split_ifs <;> simp
  have : Nonempty α := ⟨x₀⟩
  set A : Finset α := univ.filter fun x => ∃ l, Lf G l x with hA
  have memA : ∀ x, x ∈ A ↔ ∃ l, Lf G l x := by intro x; simp [hA]
  have adjL : ∀ {l x}, Lf G l x → G.Adj l x := fun hl => (hl _).2 rfl
  -- no component is a single edge
  have nosingle : ∀ {l x}, Lf G l x → ∃ w, w ≠ l ∧ G.Adj x w := by
    intro l x hl
    by_contra hcon
    push Not at hcon
    have hxl : G.Adj x l := (adjL hl).symm
    have h1 : Ne G x l = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨h1, h2, h3 | h3⟩ := mem_Ne.1 hv
      · exact hcon v h2 h3
      · exact h1 ((hl v).1 h3)
    have h2 : pend G x l = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨h1, h2, h3 | h3⟩ := mem_pend.1 hv
      · exact hcon v h2 (adjL h3).symm
      · exact h1 ((hl v).1 (adjL h3).symm)
    have i1 := irr x l hxl
    have i2 := heps x l
    rw [h1, h2, card_empty] at i1
    omega
  have cnl : ∀ {x}, x ∈ A → ∀ y, ¬ Lf G x y := by
    intro x hx y hxy
    obtain ⟨l, hl⟩ := (memA x).1 hx
    obtain ⟨w, hw, hxw⟩ := nosingle hl
    exact hw (((hxy w).1 hxw).trans ((hxy l).1 (adjL hl).symm).symm)
  let lv : α → Finset α := fun x => univ.filter fun l => Lf G l x
  have mlv : ∀ {x l}, l ∈ lv x ↔ Lf G l x := by intro x l; simp [lv]
  have lvnb : ∀ x, lv x ⊆ nb G x := fun x l hl => mem_nb.2 (adjL (mlv.1 hl)).symm
  -- inequality (12)
  have eq12 : ∀ x ∈ A, T + 1 ≤ #(nb G x) + #(lv x) := by
    intro x hx
    obtain ⟨l, hl⟩ := (memA x).1 hx
    have hxl : G.Adj x l := (adjL hl).symm
    have h1 : Ne G x l ⊆ (nb G x).erase l := by
      intro v hv
      obtain ⟨h1, h2, h3 | h3⟩ := mem_Ne.1 hv
      · exact mem_erase.2 ⟨h2, mem_nb.2 h3⟩
      · exact absurd ((hl v).1 h3) h1
    have h2 : pend G x l ⊆ (lv x).erase l := by
      intro v hv
      obtain ⟨h1, h2, h3 | h3⟩ := mem_pend.1 hv
      · exact mem_erase.2 ⟨h2, mlv.2 h3⟩
      · exact absurd ((hl v).1 (adjL h3).symm) h1
    have c1 := card_le_card h1
    have c2 := card_le_card h2
    have e1 := card_erase_add_one (mem_nb.2 hxl)
    have e2 := card_erase_add_one (mlv.2 hl)
    have := irr x l hxl
    have := heps x l
    omega
  -- two centres are not adjacent
  have half : ∀ x ∈ A, ∀ x' ∈ A, G.Adj x x' → #(lv x') + 1 ≤ #(lv x) := by
    intro x hx x' hx' hxx
    have hsub : (nb G x).erase x' ∪ lv x' ⊆ Ne G x x' := by
      intro v hv
      rcases mem_union.1 hv with hv | hv
      · obtain ⟨h1, h2⟩ := mem_erase.1 hv
        exact mem_Ne.2 ⟨(mem_nb.1 h2).ne', h1, Or.inl (mem_nb.1 h2)⟩
      · have hv' := mlv.1 hv
        exact mem_Ne.2 ⟨fun h => cnl hx x' (h ▸ hv'), (adjL hv').ne, Or.inr (adjL hv').symm⟩
    have hdis : Disjoint ((nb G x).erase x') (lv x') := by
      rw [disjoint_left]
      intro v h1 h2
      exact hxx.ne (((mlv.1 h2) x).1 (mem_nb.1 (mem_erase.1 h1).2).symm)
    have c := card_le_card hsub
    rw [card_union_of_disjoint hdis] at c
    have e1 := card_erase_add_one (mem_nb.2 hxx)
    have := Ne_card h hxx
    have := eq12 x hx
    omega
  have nonadj : ∀ x ∈ A, ∀ x' ∈ A, ¬ G.Adj x x' := by
    intro x hx x' hx' hxx
    have := half x hx x' hx' hxx
    have := half x' hx' x hx hxx.symm
    omega
  have ex : ∀ x, x ∈ A → ∃ l, Lf G l x := fun x hx => (memA x).1 hx
  choose! l hl using ex
  have linj : ∀ x ∈ A, ∀ x' ∈ A, l x = l x' → x = x' := by
    intro x hx x' hx' he
    exact ((hl x' hx') x).1 (he ▸ adjL (hl x hx))
  -- inequality (13)
  have eq13 : ∀ x ∈ A, #(nb G x) + #A ≤ T + 1 := by
    intro x hx
    have hxl : G.Adj x (l x) := (adjL (hl x hx)).symm
    obtain ⟨B, hxB, hlB, hc, hB⟩ := h x (l x) hxl
    have hNe := Ne_subset hxB hlB hB
    let ψ : α → α := fun x' => if x' ∈ B then x' else l x'
    have hsub : (nb G x).erase (l x) ∪ (A.erase x).image ψ ⊆ B := by
      intro v hv
      rcases mem_union.1 hv with hv | hv
      · obtain ⟨h1, h2⟩ := mem_erase.1 hv
        exact hNe (mem_Ne.2 ⟨(mem_nb.1 h2).ne', h1, Or.inl (mem_nb.1 h2)⟩)
      · obtain ⟨x', hx', rfl⟩ := mem_image.1 hv
        obtain ⟨h1, h2⟩ := mem_erase.1 hx'
        by_cases hB' : x' ∈ B
        · simp [ψ, hB']
        · simp only [ψ, hB', ite_false]
          refine (hB x' (l x') (adjL (hl x' h2)).symm ?_).resolve_left hB'
          exact sym2_ne (fun h _ => h1 h) (fun h _ => cnl h2 x (h ▸ hl x hx))
    have hdis : Disjoint ((nb G x).erase (l x)) ((A.erase x).image ψ) := by
      rw [disjoint_left]
      intro v h1 h2
      have h1 := mem_nb.1 (mem_erase.1 h1).2
      obtain ⟨x', hx', rfl⟩ := mem_image.1 h2
      obtain ⟨h3, h4⟩ := mem_erase.1 hx'
      by_cases hB' : x' ∈ B
      · simp only [ψ, hB', ite_true] at h1
        exact nonadj x hx x' h4 h1
      · simp only [ψ, hB', ite_false] at h1
        exact h3 (((hl x' h4) x).1 h1.symm).symm
    have hinj : Set.InjOn ψ (A.erase x : Finset α) := by
      intro a ha b hb hab
      have ha := (mem_erase.1 (mem_coe.1 ha)).2
      have hb := (mem_erase.1 (mem_coe.1 hb)).2
      by_cases ha' : a ∈ B <;> by_cases hb' : b ∈ B <;>
        simp only [ψ, ha', hb', ite_true, ite_false] at hab
      · exact hab
      · exact absurd (hab ▸ hl b hb) (cnl ha b)
      · exact absurd (hab ▸ hl a ha) (cnl hb a)
      · exact linj a ha b hb hab
    have c := card_le_card hsub
    rw [card_union_of_disjoint hdis, card_image_of_injOn hinj] at c
    have e1 := card_erase_add_one (mem_nb.2 hxl)
    have e2 := card_erase_add_one hx
    omega
  have hx₀ : x₀ ∈ A := (memA x₀).2 ⟨l₀, h₀⟩
  have hp : 2 * #A ≤ T + 1 := by
    have := eq12 x₀ hx₀
    have := eq13 x₀ hx₀
    have := card_le_card (lvnb x₀)
    omega
  -- every edge contains a centre
  have star : ∀ u v, G.Adj u v → u ∉ A → v ∉ A →
      T ≤ #(Ne G u v) + 1 ∧ (∀ w, ¬ (G.Adj u w ∧ G.Adj v w)) ∧
      ∀ x ∈ A, G.Adj u x ∨ G.Adj v x := by
    intro u v huv hu hv
    have hpend : pend G u v = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨-, -, h3 | h3⟩ := mem_pend.1 hw
      · exact hu ((memA u).2 ⟨w, h3⟩)
      · exact hv ((memA v).2 ⟨w, h3⟩)
    have i := irr u v huv
    have c := Ne_card h huv
    rw [hpend, card_empty] at i
    have e := heps u v
    refine ⟨by omega, ?_, ?_⟩
    · have : eps G u v = 1 := by omega
      unfold eps at this
      split_ifs at this with hw
      push Not at hw
      intro w hw'
      exact hw w hw'.1 hw'.2
    · intro x hx
      obtain ⟨B, huB, hvB, hc, hB⟩ := h u v huv
      have hEq : Ne G u v = B := eq_of_subset_of_card_le (Ne_subset huB hvB hB) (by omega)
      have hlx := hl x hx
      have hnotN : l x ∉ Ne G u v := by
        intro hmem
        obtain ⟨-, -, h3 | h3⟩ := mem_Ne.1 hmem
        · exact hu ((hlx u).1 h3.symm ▸ hx)
        · exact hv ((hlx v).1 h3.symm ▸ hx)
      have := hB x (l x) (adjL hlx).symm
        (sym2_ne (fun h _ => hu (h ▸ hx)) (fun h _ => hv (h ▸ hx)))
      rw [← hEq] at this
      rcases this with h | h
      · exact (mem_Ne.1 h).2.2
      · exact absurd h hnotN
  have centre' : ∀ u v x, G.Adj u v → u ∉ A → v ∉ A → x ∈ A → G.Adj v x → False := by
    intro u v x huv hu hv hx hvx
    obtain ⟨hcard, hno, hst⟩ := star u v huv hu hv
    have hux : ¬ G.Adj u x := fun h => hno x ⟨h, hvx⟩
    obtain ⟨B, hxB, hvB, hc, hB⟩ := h x v hvx.symm
    have hNe := Ne_subset hxB hvB hB
    have hlx := hl x hx
    have hxu : u ≠ x := fun h => hu (h ▸ hx)
    have hxv : v ≠ x := hvx.ne
    have hlv : l x ≠ v := by
      intro he
      exact hxu ((hlx u).1 (he ▸ huv.symm))
    have hlu : l x ≠ u := by
      intro he
      exact hxv ((hlx v).1 (he ▸ huv))
    have hlB : l x ∈ B := hNe (mem_Ne.2 ⟨(adjL hlx).ne, hlv, Or.inl (adjL hlx).symm⟩)
    have huB : u ∈ B := hNe (mem_Ne.2 ⟨hxu, huv.ne, Or.inr huv.symm⟩)
    let S := insert (l x) (Ne G u v)
    have hlN : l x ∉ Ne G u v := by
      intro hmem
      obtain ⟨-, -, h3 | h3⟩ := mem_Ne.1 hmem
      · exact hxu ((hlx u).1 h3.symm)
      · exact hxv ((hlx v).1 h3.symm)
    have huS : u ∉ S := by
      intro hmem
      rcases mem_insert.1 hmem with h | h
      · exact hlu h.symm
      · exact (mem_Ne.1 h).1 rfl
    have hvS : v ∉ S := by
      intro hmem
      rcases mem_insert.1 hmem with h | h
      · exact hlv h.symm
      · exact (mem_Ne.1 h).2.1 rfl
    -- the elements of `S` outside `B`, other than `x`, are centres
    have hcen : ∀ w ∈ S, w ≠ x → w ∉ B → w ∈ A := by
      intro w hw hwx hwB
      rcases mem_insert.1 hw with h | h
      · exact absurd (h ▸ hlB) hwB
      obtain ⟨h1, h2, h3 | h3⟩ := mem_Ne.1 h
      · by_contra hwA
        obtain ⟨-, -, hst'⟩ := star u w h3 hu hwA
        exact hwB (hNe (mem_Ne.2 ⟨hwx, h2, Or.inl ((hst' x hx).resolve_left hux).symm⟩))
      · exact absurd (hNe (mem_Ne.2 ⟨hwx, h2, Or.inr h3⟩)) hwB
    let φ : α → α := fun w => if w = x then u else if w ∈ B then w else l w
    have φ1 : φ x = u := by simp [φ]
    have φ2 : ∀ w, w ≠ x → w ∈ B → φ w = w := by intro w h1 h2; simp [φ, h1, h2]
    have φ3 : ∀ w, w ≠ x → w ∉ B → φ w = l w := by intro w h1 h2; simp [φ, h1, h2]
    have hmaps : ∀ w ∈ S, φ w ∈ B := by
      intro w hw
      by_cases h1 : w = x
      · rw [h1, φ1]; exact huB
      by_cases h2 : w ∈ B
      · rw [φ2 w h1 h2]; exact h2
      rw [φ3 w h1 h2]
      have hwA := hcen w hw h1 h2
      refine (hB w (l w) (adjL (hl w hwA)).symm ?_).resolve_left h2
      exact sym2_ne (fun h _ => h1 h) (fun h _ => hvS (h ▸ hw))
    -- the leaf of a centre `w ≠ x` lying in `S` is not in `S ∪ {u}`
    have hleaf : ∀ w ∈ S, w ≠ x → w ∉ B → l w ≠ u ∧ l w ∉ S := by
      intro w hw h1 h2
      have hwA := hcen w hw h1 h2
      have hlw := hl w hwA
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have : v = w := (hlw v).1 (h ▸ huv)
        exact hvS (this ▸ hw)
      rcases mem_insert.1 h with h | h
      · exact h1 (linj w hwA x hx h)
      obtain ⟨-, -, h3 | h3⟩ := mem_Ne.1 h
      · exact huS ((hlw u).1 h3.symm ▸ hw)
      · exact hvS ((hlw v).1 h3.symm ▸ hw)
    have hinj : Set.InjOn φ (S : Finset α) := by
      intro a ha b hb hab
      have ha := mem_coe.1 ha
      have hb := mem_coe.1 hb
      by_cases a1 : a = x
      · by_cases b1 : b = x
        · exact a1.trans b1.symm
        rw [a1, φ1] at hab
        by_cases b2 : b ∈ B
        · rw [φ2 b b1 b2] at hab
          exact absurd (hab ▸ hb) huS
        · rw [φ3 b b1 b2] at hab
          exact absurd hab.symm (hleaf b hb b1 b2).1
      by_cases b1 : b = x
      · rw [b1, φ1] at hab
        by_cases a2 : a ∈ B
        · rw [φ2 a a1 a2] at hab
          exact absurd (hab ▸ ha) huS
        · rw [φ3 a a1 a2] at hab
          exact absurd hab (hleaf a ha a1 a2).1
      by_cases a2 : a ∈ B
      · by_cases b2 : b ∈ B
        · rwa [φ2 a a1 a2, φ2 b b1 b2] at hab
        · rw [φ2 a a1 a2, φ3 b b1 b2] at hab
          exact absurd (hab ▸ ha) (hleaf b hb b1 b2).2
      · by_cases b2 : b ∈ B
        · rw [φ3 a a1 a2, φ2 b b1 b2] at hab
          exact absurd (hab ▸ hb) (hleaf a ha a1 a2).2
        · rw [φ3 a a1 a2, φ3 b b1 b2] at hab
          exact linj a (hcen a ha a1 a2) b (hcen b hb b1 b2) hab
    have c := card_le_card_of_injOn φ hmaps hinj
    have : #S = #(Ne G u v) + 1 := card_insert_of_notMem hlN
    omega
  have centre : ∀ u v, G.Adj u v → u ∈ A ∨ v ∈ A := by
    intro u v huv
    by_contra hcon
    push Not at hcon
    obtain ⟨-, -, hst⟩ := star u v huv hcon.1 hcon.2
    rcases hst x₀ hx₀ with h | h
    · exact centre' v u x₀ huv.symm hcon.2 hcon.1 hx₀ h
    · exact centre' u v x₀ huv hcon.1 hcon.2 hx₀ h
  -- the induction step
  let D : Finset (Sym2 α) := A.image fun x => s(x, l x)
  obtain ⟨G', hG'⟩ : ∃ G' : SimpleGraph α, ∀ u v, G'.Adj u v ↔ G.Adj u v ∧ s(u, v) ∉ D :=
    ⟨{ Adj := fun u v => G.Adj u v ∧ s(u, v) ∉ D
       symm := ⟨fun u v h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
       loopless := ⟨fun _ h => h.1.ne rfl⟩ }, fun _ _ => Iff.rfl⟩
  have memD : ∀ x ∈ A, s(x, l x) ∈ D := fun x hx => mem_image_of_mem _ hx
  have hprop : ∀ x v, x ∈ A → G'.Adj x v → ∃ B : Finset α, x ∉ B ∧ v ∉ B ∧ #B + 1 ≤ T - 1 ∧
      ∀ a b, G'.Adj a b → s(a, b) ≠ s(x, v) → a ∈ B ∨ b ∈ B := by
    intro x v hx hxv'
    obtain ⟨hxv, hD⟩ := (hG' _ _).1 hxv'
    obtain ⟨B, hxB, hvB, hc, hB⟩ := h x v hxv
    have hlB : l x ∈ B := by
      refine (hB x (l x) (adjL (hl x hx)).symm ?_).resolve_left hxB
      intro he
      exact hD (he ▸ memD x hx)
    refine ⟨B \ A.image l, by simp [hxB], by simp [hvB], ?_, ?_⟩
    · have : B \ A.image l ⊆ B.erase (l x) := by
        intro w hw
        obtain ⟨h1, h2⟩ := mem_sdiff.1 hw
        refine mem_erase.2 ⟨?_, h1⟩
        rintro rfl
        exact h2 (mem_image_of_mem _ hx)
      have c := card_le_card this
      have := card_erase_add_one hlB
      omega
    · have key : ∀ a b, G'.Adj a b → a ∉ A.image l := by
        intro a b hab₀ hmem
        obtain ⟨hab, hab'⟩ := (hG' _ _).1 hab₀
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hmem
        have hby : b = y := ((hl y hy) b).1 hab
        rw [hby, Sym2.eq_swap] at hab'
        exact hab' (memD _ hy)
      intro a b hab hne
      rcases hB a b ((hG' _ _).1 hab).1 hne with h | h
      · exact Or.inl (mem_sdiff.2 ⟨h, key a b hab⟩)
      · exact Or.inr (mem_sdiff.2 ⟨h, key b a hab.symm⟩)
  refine ⟨G', A, ?_, ?_, hp, centre, nonadj, fun x hx => ⟨eq12 x hx, eq13 x hx⟩⟩
  · intro u v huv
    rcases centre u v ((hG' _ _).1 huv).1 with hu | hv
    · exact hprop u v hu huv
    · obtain ⟨B, h1, h2, h3, h4⟩ := hprop v u hv huv.symm
      exact ⟨B, h2, h1, h3, fun a b hab hne => h4 a b hab (by rwa [Sym2.eq_swap (a := v)])⟩
  · have he : G.edgeFinset ⊆ G'.edgeFinset ∪ D := by
      intro e
      induction e using Sym2.ind with
      | _ a b =>
        intro hab
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hab
        by_cases hD : s(a, b) ∈ D
        · exact mem_union_right _ hD
        · refine mem_union_left _ ?_
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          exact (hG' _ _).2 ⟨hab, hD⟩
    have hv : verts G ⊆ verts G' ∪ A.image l := by
      intro v hv
      by_cases hvl : v ∈ A.image l
      · exact mem_union_right _ hvl
      refine mem_union_left _ (mem_verts.2 ?_)
      by_cases hvA : v ∈ A
      · obtain ⟨w, hw, hvw⟩ := nosingle (hl v hvA)
        refine ⟨w, (hG' _ _).2 ⟨hvw, fun hD => ?_⟩⟩
        obtain ⟨x, hx, hxe⟩ := mem_image.1 hD
        rcases Sym2.eq_iff.1 hxe with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · subst h1; exact hw h2.symm
        · exact hvl (h2 ▸ mem_image_of_mem _ hx)
      · obtain ⟨w, hvw⟩ := mem_verts.1 hv
        refine ⟨w, (hG' _ _).2 ⟨hvw, fun hD => ?_⟩⟩
        obtain ⟨x, hx, hxe⟩ := mem_image.1 hD
        rcases Sym2.eq_iff.1 hxe with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hvA (h1 ▸ hx)
        · exact hvl (h2 ▸ mem_image_of_mem _ hx)
    have c1 := (card_le_card he).trans (card_union_le _ _)
    have c2 := (card_le_card hv).trans (card_union_le _ _)
    have c3 : #D ≤ #A := card_image_le
    have c4 : #(A.image l) ≤ #A := card_image_le
    omega

end Leaves

/-! ### Graphs without leaves -/

section NoLeaves

variable {G : SimpleGraph α} {T : ℕ}

/-- If the contraction step fails for every edge and there are no leaves, then `G` has no triangles,
and it has at most `T + 1` vertices or is `d`-regular with `2 * d = T + 1` and at most `3 * d - 1`
vertices. -/
lemma noleaf_struct (h : PropPi G T)
    (irr : ∀ x y, G.Adj x y → T ≤ #(Ne G x y) + #(pend G x y) + eps G x y)
    (hno : ∀ l x, ¬ Lf G l x) (hE : ∃ x y, G.Adj x y) :
    (∀ x y w, G.Adj x y → G.Adj x w → ¬ G.Adj y w) ∧
      (#(verts G) ≤ T + 1 ∨ ∃ d, 1 ≤ d ∧ 2 * d = T + 1 ∧ (∀ v ∈ verts G, #(nb G v) = d) ∧
        #(verts G) + 1 ≤ 3 * d) := by
  have hpend : ∀ x y, pend G x y = ∅ := by
    intro x y
    rw [eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨-, -, h3 | h3⟩ := mem_pend.1 hv
    · exact hno _ _ h3
    · exact hno _ _ h3
  have base : ∀ x y, G.Adj x y → #(Ne G x y) + 1 = T ∧ ∀ w, G.Adj x w → ¬ G.Adj y w := by
    intro x y hxy
    have i := irr x y hxy
    have c := Ne_card h hxy
    rw [hpend, card_empty] at i
    unfold eps at i
    split_ifs at i with hw
    · omega
    · push Not at hw
      exact ⟨by omega, hw⟩
  have tri : ∀ x y w, G.Adj x y → G.Adj x w → ¬ G.Adj y w := fun x y w hxy => (base x y hxy).2 w
  -- two disjoint edges are joined by an edge
  have h14' : ∀ x y u v, G.Adj x y → G.Adj u v → u ≠ x → u ≠ y →
      G.Adj x u ∨ G.Adj y u ∨ G.Adj x v ∨ G.Adj y v := by
    intro x y u v hxy huv h1 h2
    obtain ⟨B, hxB, hyB, hc, hB⟩ := h x y hxy
    have hEq : Ne G x y = B :=
      eq_of_subset_of_card_le (Ne_subset hxB hyB hB) (by have := (base x y hxy).1; omega)
    have := hB u v huv (sym2_ne (fun h _ => h1 h) (fun h _ => h2 h))
    rw [← hEq] at this
    rcases this with h | h
    · rcases (mem_Ne.1 h).2.2 with h | h <;> tauto
    · rcases (mem_Ne.1 h).2.2 with h | h <;> tauto
  have hdisj : ∀ x y, G.Adj x y → Disjoint (nb G x) (nb G y) := by
    intro x y hxy
    rw [disjoint_left]
    intro w h1 h2
    exact tri x y w hxy (mem_nb.1 h1) (mem_nb.1 h2)
  have hsum : ∀ x y, G.Adj x y → #(nb G x) + #(nb G y) = T + 1 := by
    intro x y hxy
    rw [← card_union_of_disjoint (hdisj x y hxy)]
    have : nb G x ∪ nb G y = insert x (insert y (Ne G x y)) := by
      ext v
      simp only [mem_union, mem_nb, mem_insert, mem_Ne]
      constructor
      · intro hv; tauto
      · rintro (rfl | rfl | hv)
        · exact Or.inr hxy.symm
        · exact Or.inl hxy
        · exact hv.2.2
    rw [this, card_insert_of_notMem, card_insert_of_notMem]
    · have := (base x y hxy).1; omega
    · simp [mem_Ne]
    · simp [mem_Ne, hxy.ne]
  refine ⟨tri, ?_⟩
  obtain ⟨x, y, hxy⟩ := hE
  by_cases hR : ∃ r ∈ verts G, ¬ G.Adj x r ∧ ¬ G.Adj y r
  swap
  · -- all vertices are neighbours of `x` or `y`
    push Not at hR
    left
    rw [← hsum x y hxy, ← card_union_of_disjoint (hdisj x y hxy)]
    refine card_le_card fun v hv => ?_
    simp only [mem_union, mem_nb]
    by_cases h1 : G.Adj x v
    · exact Or.inl h1
    · exact Or.inr (hR v hv h1)
  · -- the regular case
    right
    obtain ⟨r₀, hr₀V, hr₀x, hr₀y⟩ := hR
    -- a neighbour of `r` is a neighbour of `x` or `y`
    have hnbr : ∀ r w, ¬ G.Adj x r → ¬ G.Adj y r → G.Adj r w → G.Adj x w ∨ G.Adj y w := by
      intro r w h1 h2 hrw
      have hrx : r ≠ x := by rintro rfl; exact h2 hxy.symm
      have hry : r ≠ y := by rintro rfl; exact h1 hxy
      have := h14' x y r w hxy hrw hrx hry
      tauto
    have other : ∀ x y r w, G.Adj x y → (∀ w, G.Adj r w → G.Adj x w ∨ G.Adj y w) →
        ¬ G.Adj y r → G.Adj r w → G.Adj x w → ∃ y₁, G.Adj r y₁ ∧ G.Adj y y₁ := by
      intro x y r w hxy hn h2 hrw hxw
      by_contra hcon
      push Not at hcon
      have hsub : nb G r ⊆ (nb G x).erase y := by
        intro v hv
        have hv := mem_nb.1 hv
        refine mem_erase.2 ⟨?_, mem_nb.2 ((hn v hv).resolve_right (hcon v hv))⟩
        rintro rfl; exact h2 hv.symm
      have c := card_le_card hsub
      have e := card_erase_add_one (mem_nb.2 hxy)
      have := hsum r w hrw
      have := hsum x w hxw
      omega
    have both : ∀ r ∈ verts G, ¬ G.Adj x r → ¬ G.Adj y r →
        (∃ x₁, G.Adj r x₁ ∧ G.Adj x x₁) ∧ ∃ y₁, G.Adj r y₁ ∧ G.Adj y y₁ := by
      intro r hr h1 h2
      obtain ⟨w, hrw⟩ := mem_verts.1 hr
      have hn := fun w => hnbr r w h1 h2
      rcases hn w hrw with h | h
      · exact ⟨⟨w, hrw, h⟩, other x y r w hxy hn h2 hrw h⟩
      · exact ⟨other y x r w hxy.symm (fun w hw => (hn w hw).symm) h1 hrw h, ⟨w, hrw, h⟩⟩
    obtain ⟨⟨x₁, hr₀x₁, hxx₁⟩, ⟨y₁, hr₀y₁, hyy₁⟩⟩ := both r₀ hr₀V hr₀x hr₀y
    obtain ⟨d, hd⟩ : ∃ d, #(nb G x) = d := ⟨_, rfl⟩
    have dr : #(nb G r₀) = d := by
      have := hsum r₀ x₁ hr₀x₁; have := hsum x x₁ hxx₁; omega
    have dy : #(nb G y) = d := by
      have := hsum r₀ y₁ hr₀y₁; have := hsum y y₁ hyy₁; omega
    have hdT : 2 * d = T + 1 := by have := hsum x y hxy; omega
    have dx₁ : #(nb G x₁) = d := by have := hsum x x₁ hxx₁; omega
    have hdeg : ∀ v ∈ verts G, #(nb G v) = d := by
      intro v hv
      by_cases h1 : G.Adj x v
      · have := hsum x v h1; omega
      by_cases h2 : G.Adj y v
      · have := hsum y v h2; omega
      obtain ⟨⟨x', h3, h4⟩, -⟩ := both v hv h1 h2
      have := hsum v x' h3; have := hsum x x' h4; omega
    -- the remaining vertices are all adjacent to `x₁`
    have hRsub : (verts G).filter (fun r => ¬ G.Adj x r ∧ ¬ G.Adj y r) ⊆ (nb G x₁).erase x := by
      intro r hr
      obtain ⟨hrV, h1, h2⟩ := mem_filter.1 hr
      have hrx : r ≠ x := by rintro rfl; exact h2 hxy.symm
      refine mem_erase.2 ⟨hrx, mem_nb.2 ?_⟩
      by_contra hcon
      have hrx₁ : ¬ G.Adj r x₁ := fun h => hcon h.symm
      have hr₀r : ¬ G.Adj r₀ r := by
        intro h
        rcases hnbr r₀ r hr₀x hr₀y h with h | h
        · exact h1 h
        · exact h2 h
      have hrne : r ≠ r₀ := by rintro rfl; exact hrx₁ hr₀x₁
      -- a neighbour `z` of `r` that is not a neighbour of `r₀`
      obtain ⟨z, hz, hz'⟩ : ∃ z, G.Adj r z ∧ ¬ G.Adj r₀ z := by
        by_contra hc
        push Not at hc
        have hsub : nb G r ⊆ (nb G r₀).erase x₁ := by
          intro v hv
          have hv := mem_nb.1 hv
          refine mem_erase.2 ⟨?_, mem_nb.2 (hc v hv)⟩
          rintro rfl; exact hrx₁ hv
        have c := card_le_card hsub
        have e := card_erase_add_one (mem_nb.2 hr₀x₁)
        have := hdeg r hrV
        omega
      rcases hnbr r z h1 h2 hz with hxz | hyz
      · -- `z` is a neighbour of `x`
        have := h14' r₀ x₁ r z hr₀x₁ hz hrne (by rintro rfl; exact h1 hxx₁)
        rcases this with h | h | h | h
        · exact hr₀r h
        · exact hcon h
        · exact hz' h
        · exact tri x x₁ z hxx₁ hxz h
      · -- `z` is a neighbour of `y`
        by_cases hy : G.Adj r y₁
        · have := h14' x x₁ r y₁ hxx₁ hy hrx (by rintro rfl; exact h1 hxx₁)
          rcases this with h | h | h | h
          · exact h1 h
          · exact hcon h
          · exact tri x y y₁ hxy h hyy₁
          · exact tri r₀ x₁ y₁ hr₀x₁ hr₀y₁ h
        · have := h14' r₀ y₁ r z hr₀y₁ hz hrne (by rintro rfl; exact h2 hyy₁)
          rcases this with h | h | h | h
          · exact hr₀r h
          · exact hy h.symm
          · exact hz' h
          · exact tri y y₁ z hyy₁ hyz h
    have hV : #(verts G) + 1 ≤ 3 * d := by
      have c := card_le_card hRsub
      have e := card_erase_add_one (mem_nb.2 hxx₁.symm)
      have hsub : verts G ⊆ (nb G x ∪ nb G y) ∪
          (verts G).filter (fun r => ¬ G.Adj x r ∧ ¬ G.Adj y r) := by
        intro v hv
        simp only [mem_union, mem_nb, mem_filter]
        tauto
      have c2 := (card_le_card hsub).trans (card_union_le _ _)
      have c3 := card_union_le (nb G x) (nb G y)
      omega
    exact ⟨d, hd ▸ card_pos.2 ⟨y, mem_nb.2 hxy⟩, hdT, hdeg, hV⟩

/-- A graph with at most `T + 1` non-isolated vertices has at most `(T + 1).choose 2` edges. -/
lemma small_case (hV : #(verts G) ≤ T + 1) :
    2 * (#G.edgeFinset + #(verts G)) ≤ (T + 2) * (T + 1) := by
  rcases Nat.eq_zero_or_pos #(verts G) with h0 | hpos
  · have h2 := sum_nb G
    rw [card_eq_zero.1 h0, sum_empty] at h2
    have : #G.edgeFinset = 0 := by omega
    rw [this, h0]; simp
  have hdeg : ∀ v ∈ verts G, #(nb G v) ≤ #(verts G) - 1 := by
    intro v hv
    rw [← card_erase_of_mem hv]
    refine card_le_card fun w hw => ?_
    have hw := mem_nb.1 hw
    exact mem_erase.2 ⟨hw.ne', mem_verts.2 ⟨v, hw.symm⟩⟩
  have h1 := sum_le_card_nsmul _ _ _ hdeg
  rw [sum_nb, smul_eq_mul] at h1
  obtain ⟨n, hn⟩ : ∃ n, #(verts G) = n + 1 := ⟨#(verts G) - 1, by omega⟩
  rw [hn] at h1 hV ⊢
  simp only [Nat.add_sub_cancel] at h1
  have h2 : n * n ≤ T * T := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

lemma noleaf_case (h : PropPi G T)
    (irr : ∀ x y, G.Adj x y → T ≤ #(Ne G x y) + #(pend G x y) + eps G x y)
    (hno : ∀ l x, ¬ Lf G l x) :
    2 * (#G.edgeFinset + #(verts G)) ≤ (T + 2) * (T + 1) := by
  by_cases hE : ∃ x y, G.Adj x y
  swap
  · refine small_case ?_
    have : verts G = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨w, hw⟩ := mem_verts.1 hv
      exact hE ⟨v, w, hw⟩
    rw [this, card_empty]; exact Nat.zero_le _
  obtain ⟨-, hV | ⟨d, hdpos, hdT, hdeg, hV⟩⟩ := noleaf_struct h irr hno hE
  · exact small_case hV
  have h1 := sum_nb G
  rw [sum_congr rfl hdeg, sum_const, smul_eq_mul] at h1
  obtain ⟨k, hk⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hT' : T = 2 * k + 1 := by omega
  rw [hk] at h1 hV
  rw [hT']
  have hk2 : k ≤ k * k := Nat.le_mul_self k
  have hm := Nat.mul_le_mul_right (k + 3) hV
  nlinarith

end NoLeaves

lemma choose_two_mul (n : ℕ) : 2 * (n + 2).choose 2 = (n + 2) * (n + 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (n + 2)).two_dvd

theorem graph_bound_verts (T : ℕ) : ∀ G : SimpleGraph α, PropPi G T →
    #G.edgeFinset + #(verts G) ≤ (T + 2).choose 2 := by
  have empty : ∀ G : SimpleGraph α, (∀ x y, ¬ G.Adj x y) → #G.edgeFinset + #(verts G) = 0 := by
    intro G hE
    have h1 : verts G = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨w, hw⟩ := mem_verts.1 hv
      exact hE v w hw
    have h2 := sum_nb G
    rw [h1, sum_empty] at h2
    rw [h1, card_empty]
    omega
  induction T with
  | zero =>
    intro G h
    rw [empty G]
    · exact Nat.zero_le _
    · intro x y hxy
      have := Ne_card h hxy
      omega
  | succ n ih =>
    intro G h
    have hs : (n + 1 + 2).choose 2 = (n + 2).choose 2 + (n + 2) := by
      have := choose_two_mul (n + 1)
      have := choose_two_mul n
      nlinarith
    by_cases irr : ∀ x y, G.Adj x y → n + 1 ≤ #(Ne G x y) + #(pend G x y) + eps G x y
    swap
    · push Not at irr
      obtain ⟨x, y, hxy, hlt⟩ := irr
      have h1 := ih _ (contr_prop h hxy)
      have h2 := contr_edges G (x := x) (y := y)
      have h3 := contr_verts G (x := x) (y := y)
      omega
    by_cases hl : ∃ l x, Lf G l x
    swap
    · push Not at hl
      have h1 := noleaf_case h irr hl
      have h2 := choose_two_mul (n + 1)
      omega
    obtain ⟨l, x, hlx⟩ := hl
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · -- `T = 1`: the graph has only one edge
      have hadj : G.Adj l x := (hlx x).2 rfl
      obtain ⟨B, -, -, hc, hB⟩ := h l x hadj
      have hB0 : B = ∅ := card_eq_zero.1 (by omega)
      subst hB0
      have he : G.edgeFinset ⊆ {s(l, x)} := by
        intro e
        induction e using Sym2.ind with
        | _ a b =>
          intro hab
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hab
          rw [mem_singleton]
          by_contra hne
          rcases hB a b hab hne with h | h
          · exact notMem_empty _ h
          · exact notMem_empty _ h
      have hv : verts G ⊆ {l, x} := by
        intro v hv
        obtain ⟨w, hw⟩ := mem_verts.1 hv
        have := he (show s(v, w) ∈ G.edgeFinset by
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hw)
        rcases Sym2.eq_iff.1 (mem_singleton.1 this) with h | h
        · simp [h.1]
        · simp [h.1]
      have c1 := card_le_card he
      have c2 := (card_le_card hv).trans card_le_two
      rw [card_singleton] at c1
      have : (0 + 1 + 2).choose 2 = 3 := rfl
      omega
    · obtain ⟨G', A, h1, h2, h2', -⟩ := leaf_case (by omega) h irr hlx
      have h3 := ih G' (by simpa using h1)
      omega

/-- **The graph bound.** Let `G` be a finite simple graph such that for every edge `xy` there is a
set `B` of at most `T - 1` vertices with `x, y ∉ B` that meets every edge different from `xy`.
Then `|E(G)| + |V(G)| ≤ (T + 2).choose 2`, where `V(G)` is the set of non-isolated vertices. -/
theorem graph_bound (G : SimpleGraph α) (T : ℕ)
    (h : ∀ x y, G.Adj x y → ∃ B : Finset α, x ∉ B ∧ y ∉ B ∧ #B + 1 ≤ T ∧
      ∀ u v, G.Adj u v → s(u, v) ≠ s(x, y) → u ∈ B ∨ v ∈ B) :
    G.edgeSet.ncard + G.support.ncard ≤ (T + 2).choose 2 := by
  have h1 := graph_bound_verts T G h
  have h2 : G.edgeSet.ncard = #G.edgeFinset := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have h3 : G.support.ncard = #(verts G) := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp [SimpleGraph.mem_support]
  rw [h2, h3]
  exact h1

end SP
