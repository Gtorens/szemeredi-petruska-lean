module

public import Mathlib

/-!
# The decomposition theorem

`SP.decomposition`: the vertex set of a `3`-uniform `τ`-critical hypergraph `H` is the disjoint union
of the vertex set of a linear subfamily of `H` and of four-element sets all of whose triples are
edges of `H`.
-/

@[expose] public section

namespace SP

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- A family of sets is linear if two different members have at most one common element. -/
def Linear (F : Finset (Finset α)) : Prop := ∀ f ∈ F, ∀ g ∈ F, f ≠ g → #(f ∩ g) ≤ 1

omit [DecidableEq α] in
/-- `S` is a transversal of `H`: it meets every edge. -/
def IsTransversal (H : Finset (Finset α)) (S : Finset α) : Prop := ∀ e ∈ H, ∃ x ∈ e, x ∈ S

/-- `τ(H) = t`: there is a transversal with `t` elements and none with fewer elements. -/
def TauEq (H : Finset (Finset α)) (t : ℕ) : Prop :=
  (∃ S, IsTransversal H S ∧ #S = t) ∧ ∀ S, IsTransversal H S → t ≤ #S

/-- `H` is `τ`-critical with `τ(H) = t`: moreover `τ(H - e) < t` for every edge `e`. -/
def Critical (H : Finset (Finset α)) (t : ℕ) : Prop :=
  TauEq H t ∧ ∀ e ∈ H, ∃ S, IsTransversal (H.erase e) S ∧ #S < t

/-- For every edge `e` of a critical hypergraph there is a set with fewer than `t` elements that
misses `e` and meets every other edge. -/
lemma Critical.exists_miss {H : Finset (Finset α)} {t : ℕ} (hc : Critical H t) {e : Finset α}
    (he : e ∈ H) : ∃ S, #S + 1 ≤ t ∧ Disjoint S e ∧ ∀ f ∈ H, f ≠ e → ∃ x ∈ f, x ∈ S := by
  obtain ⟨S, hS, hlt⟩ := hc.2 e he
  refine ⟨S, hlt, ?_, fun f hf hne => hS f (mem_erase.2 ⟨hne, hf⟩)⟩
  rw [disjoint_left]
  intro x hx hxe
  have : IsTransversal H S := by
    intro f hf
    by_cases h : f = e
    · exact ⟨x, h ▸ hxe, hx⟩
    · exact hS f (mem_erase.2 ⟨h, hf⟩)
  exact absurd (hc.1.2 S this) (by omega)

/-- Every vertex of a critical hypergraph lies in a minimum transversal. -/
lemma Critical.exists_min_mem {H : Finset (Finset α)} {t : ℕ} (hc : Critical H t) {x : α}
    {e : Finset α} (he : e ∈ H) (hx : x ∈ e) : ∃ N, IsTransversal H N ∧ x ∈ N ∧ #N = t := by
  obtain ⟨S, hS, -, hmeet⟩ := hc.exists_miss he
  have hN : IsTransversal H (insert x S) := by
    intro f hf
    by_cases h : f = e
    · exact ⟨x, h ▸ hx, mem_insert_self _ _⟩
    · obtain ⟨y, hy, hyS⟩ := hmeet f hf h
      exact ⟨y, hy, mem_insert_of_mem hyS⟩
  refine ⟨_, hN, mem_insert_self _ _, le_antisymm ?_ (hc.1.2 _ hN)⟩
  exact (card_insert_le _ _).trans hS

/-! ### Maximal linear families, indexed by cells -/

section Walk

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Finset (Finset α)}

/-- `c` lists the members of a linear subfamily of `H` covering as many vertices as possible. -/
structure Fam (H : Finset (Finset α)) (c : ι → Finset α) : Prop where
  mem : ∀ i, c i ∈ H
  lin : ∀ i j, i ≠ j → #(c i ∩ c j) ≤ 1
  max : ∀ F ⊆ H, Linear F → #(F.biUnion id) ≤ #(univ.biUnion c)

omit [Fintype ι] [DecidableEq ι] [DecidableEq α] in
/-- The vertex `w` is not covered by `c`. -/
def Unc (c : ι → Finset α) (w : α) : Prop := ∀ i, w ∉ c i

omit [DecidableEq ι] in
lemma linear_image {c : ι → Finset α} (h : ∀ i j, i ≠ j → #(c i ∩ c j) ≤ 1) :
    Linear (univ.image c) := by
  intro f hf g hg hne
  obtain ⟨i, -, rfl⟩ := mem_image.1 hf
  obtain ⟨j, -, rfl⟩ := mem_image.1 hg
  exact h i j fun hij => hne (hij ▸ rfl)

omit [DecidableEq ι] in
/-- Exchange, first part: an edge through an uncovered vertex arises from one member by replacing
one vertex. -/
lemma exch1 (h3 : ∀ e ∈ H, #e = 3) {c : ι → Finset α} (hF : Fam H c) {w : α} (hw : Unc c w)
    {h : Finset α} (hh : h ∈ H) (hwh : w ∈ h) :
    ∃ i, ∃ r ∈ c i, h = insert w ((c i).erase r) := by
  by_cases hc : ∃ i, 2 ≤ #(h ∩ c i)
  · obtain ⟨i, hi⟩ := hc
    have hsub : h ∩ c i ⊆ h.erase w := by
      intro x hx
      obtain ⟨h1, h2⟩ := mem_inter.1 hx
      refine mem_erase.2 ⟨?_, h1⟩
      rintro rfl; exact hw i h2
    have hcard : #(h.erase w) = 2 := by rw [card_erase_of_mem hwh, h3 h hh]
    have heq := eq_of_subset_of_card_le hsub (by omega)
    have hsub' : h.erase w ⊆ c i := heq ▸ inter_subset_right
    have h1 : #(c i \ h.erase w) = 1 := by
      rw [card_sdiff_of_subset hsub', h3 _ (hF.mem i), hcard]
    obtain ⟨r, hr⟩ := card_eq_one.1 h1
    have hrc : r ∈ c i := (mem_sdiff.1 (hr ▸ mem_singleton_self r)).1
    refine ⟨i, r, hrc, ?_⟩
    have : (c i).erase r = h.erase w := by
      rw [← sdiff_singleton_eq_erase, ← hr, Finset.sdiff_sdiff_eq_self hsub']
    rw [this, insert_erase hwh]
  · exfalso
    push Not at hc
    have hlin : Linear (insert h (univ.image c)) := by
      have key : ∀ g ∈ univ.image c, #(h ∩ g) ≤ 1 := by
        intro g hg
        obtain ⟨i, -, rfl⟩ := mem_image.1 hg
        have := hc i; omega
      intro f hf g hg hne
      rcases mem_insert.1 hf with rfl | hf'
      · rcases mem_insert.1 hg with rfl | hg'
        · exact absurd rfl hne
        · exact key g hg'
      · rcases mem_insert.1 hg with rfl | hg'
        · rw [inter_comm]; exact key f hf'
        · exact linear_image hF.lin f hf' g hg' hne
    have hsub : insert h (univ.image c) ⊆ H := by
      intro f hf
      rcases mem_insert.1 hf with rfl | hf'
      · exact hh
      · obtain ⟨i, -, rfl⟩ := mem_image.1 hf'
        exact hF.mem i
    have hm := hF.max _ hsub hlin
    have hcov : insert w (univ.biUnion c) ⊆ (insert h (univ.image c)).biUnion id := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx'
      · exact mem_biUnion.2 ⟨h, mem_insert_self _ _, hwh⟩
      · obtain ⟨i, -, hi⟩ := mem_biUnion.1 hx'
        exact mem_biUnion.2 ⟨c i, mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)), hi⟩
    have hwn : w ∉ univ.biUnion c := by
      intro hx
      obtain ⟨i, -, hi⟩ := mem_biUnion.1 hx
      exact hw i hi
    have := card_le_card hcov
    rw [card_insert_of_notMem hwn] at this
    omega

/-- Exchange, second part: the replacement gives again a maximal linear family, the removed vertex
is uncovered by it, and it was in no other member. -/
lemma exch2 {c : ι → Finset α} (hF : Fam H c) {w r : α} (hw : Unc c w) {i : ι} (hr : r ∈ c i)
    (hh : insert w ((c i).erase r) ∈ H) :
    Fam H (Function.update c i (insert w ((c i).erase r))) ∧
      Unc (Function.update c i (insert w ((c i).erase r))) r ∧ ∀ j, j ≠ i → r ∉ c j := by
  set h := insert w ((c i).erase r) with hdef
  set c' := Function.update c i h with hc'
  have c'i : c' i = h := by simp [hc']
  have c'j : ∀ j, j ≠ i → c' j = c j := fun j hj => by simp [hc', hj]
  have hrw : r ≠ w := by rintro rfl; exact hw i hr
  have hmem : ∀ j, c' j ∈ H := by
    intro j
    by_cases hj : j = i
    · rw [hj, c'i]; exact hh
    · rw [c'j j hj]; exact hF.mem j
  have hhj : ∀ j, j ≠ i → #(h ∩ c j) ≤ 1 := by
    intro j hj
    refine (card_le_card ?_).trans (hF.lin i j (Ne.symm hj))
    intro x hx
    obtain ⟨h1, h2⟩ := mem_inter.1 hx
    rcases mem_insert.1 h1 with rfl | h1
    · exact absurd h2 (hw j)
    · exact mem_inter.2 ⟨mem_of_mem_erase h1, h2⟩
  have hlin : ∀ a b, a ≠ b → #(c' a ∩ c' b) ≤ 1 := by
    intro a b hab
    by_cases ha : a = i
    · have hb : b ≠ i := fun hb => hab (ha.trans hb.symm)
      rw [ha, c'i, c'j b hb]; exact hhj b hb
    · by_cases hb : b = i
      · rw [hb, c'i, c'j a ha, inter_comm]; exact hhj a ha
      · rw [c'j a ha, c'j b hb]; exact hF.lin a b hab
  have hcov : ∀ x, x ≠ r → x ∈ univ.biUnion c → x ∈ univ.biUnion c' := by
    intro x hx hxc
    obtain ⟨j, -, hj⟩ := mem_biUnion.1 hxc
    by_cases hji : j = i
    · refine mem_biUnion.2 ⟨i, mem_univ _, ?_⟩
      rw [c'i]
      exact mem_insert_of_mem (mem_erase.2 ⟨hx, hji ▸ hj⟩)
    · exact mem_biUnion.2 ⟨j, mem_univ _, by rw [c'j j hji]; exact hj⟩
  have hwc' : w ∈ univ.biUnion c' :=
    mem_biUnion.2 ⟨i, mem_univ _, by rw [c'i]; exact mem_insert_self _ _⟩
  have hwn : w ∉ univ.biUnion c := by
    intro hx
    obtain ⟨j, -, hj⟩ := mem_biUnion.1 hx
    exact hw j hj
  have hle : #(univ.biUnion c') ≤ #(univ.biUnion c) := by
    have h1 := hF.max (univ.image c') (by
      intro f hf
      obtain ⟨j, -, rfl⟩ := mem_image.1 hf
      exact hmem j) (linear_image hlin)
    rwa [image_biUnion] at h1
  have hrj : ∀ j, j ≠ i → r ∉ c j := by
    intro j hj hrj
    have hsub : insert w (univ.biUnion c) ⊆ univ.biUnion c' := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact hwc'
      by_cases hxr : x = r
      · exact mem_biUnion.2 ⟨j, mem_univ _, by rw [c'j j hj, hxr]; exact hrj⟩
      · exact hcov x hxr hx
    have := card_le_card hsub
    rw [card_insert_of_notMem hwn] at this
    omega
  refine ⟨⟨hmem, hlin, fun F hFH hFl => (hF.max F hFH hFl).trans ?_⟩, ?_, hrj⟩
  · have hsub : insert w ((univ.biUnion c).erase r) ⊆ univ.biUnion c' := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact hwc'
      · exact hcov x (mem_erase.1 hx).1 (mem_erase.1 hx).2
    have h1 := card_le_card hsub
    rw [card_insert_of_notMem (fun hx => hwn (mem_of_mem_erase hx))] at h1
    have h2 := card_erase_add_one (mem_biUnion.2 ⟨i, mem_univ _, hr⟩ : r ∈ univ.biUnion c)
    omega
  · intro j
    by_cases hj : j = i
    · rw [hj, c'i]
      intro hx
      rcases mem_insert.1 hx with hx | hx
      · exact hrw hx
      · exact (mem_erase.1 hx).1 rfl
    · rw [c'j j hj]; exact hrj j hj

/-- One step of a walk: the uncovered vertex `p.2` enters cell `i` and `q.2` leaves it. -/
def Step (H : Finset (Finset α)) (p q : (ι → Finset α) × α) : Prop :=
  Fam H p.1 ∧ Unc p.1 p.2 ∧ ∃ i, q.2 ∈ p.1 i ∧ insert p.2 ((p.1 i).erase q.2) ∈ H ∧
    q.1 = Function.update p.1 i (insert p.2 ((p.1 i).erase q.2))

/-- Reachability by steps. -/
def Reach (H : Finset (Finset α)) (p q : (ι → Finset α) × α) : Prop :=
  Relation.ReflTransGen (Step H) p q

lemma Step.valid {p q : (ι → Finset α) × α} (h : Step H p q) : Fam H q.1 ∧ Unc q.1 q.2 := by
  obtain ⟨hF, hw, i, hr, hh, hq⟩ := h
  have := exch2 hF hw hr hh
  rw [hq]
  exact ⟨this.1, this.2.1⟩

lemma Step.elim {p q : (ι → Finset α) × α} (h : Step H p q) :
    ∃ i, q.2 ∈ p.1 i ∧ q.1 i = insert p.2 ((p.1 i).erase q.2) ∧ q.1 i ∈ H ∧
      (∀ j, j ≠ i → q.1 j = p.1 j) ∧ ∀ j, j ≠ i → q.2 ∉ p.1 j := by
  obtain ⟨hF, hw, i, hr, hh, hq⟩ := h
  have := exch2 hF hw hr hh
  have h1 : q.1 i = insert p.2 ((p.1 i).erase q.2) := by rw [hq]; simp
  exact ⟨i, hr, h1, h1 ▸ hh, fun j hj => by rw [hq]; simp [hj], this.2.2⟩

lemma Step.symm {p q : (ι → Finset α) × α} (h : Step H p q) : Step H q p := by
  have hv := h.valid
  obtain ⟨hF, hw, i, hr, hh, hq⟩ := h
  have h1 : q.1 i = insert p.2 ((p.1 i).erase q.2) := by rw [hq]; simp
  have h2 : p.2 ∉ (p.1 i).erase q.2 := fun hx => hw i (mem_of_mem_erase hx)
  have h3 : insert q.2 ((q.1 i).erase p.2) = p.1 i := by
    rw [h1, erase_insert h2, insert_erase hr]
  refine ⟨hv.1, hv.2, i, ?_, ?_, ?_⟩
  · rw [h1]; exact mem_insert_self _ _
  · rw [h3]; exact hF.mem i
  · rw [h3, hq]; simp

lemma Reach.symm {p q : (ι → Finset α) × α} (h : Reach H p q) : Reach H q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h2 ih => exact Relation.ReflTransGen.head h2.symm ih

lemma Reach.valid {p q : (ι → Finset α) × α} (h : Reach H p q) (hF : Fam H p.1)
    (hw : Unc p.1 p.2) : Fam H q.1 ∧ Unc q.1 q.2 := by
  induction h with
  | refl => exact ⟨hF, hw⟩
  | tail _ h _ => exact h.valid

/-- The vertices that are uncovered in some state reachable from `p₀`. -/
def InW (H : Finset (Finset α)) (p₀ : (ι → Finset α) × α) (x : α) : Prop :=
  ∃ c : ι → Finset α, Reach H p₀ (c, x)

lemma Reach.inW {p₀ p : (ι → Finset α) × α} (h : Reach H p₀ p) : InW H p₀ p.2 := ⟨p.1, h⟩

lemma once_step {p q : (ι → Finset α) × α} (h : Step H p q) {x : α}
    (hx : x = p.2 ∨ ∃ i, ∀ j, x ∈ p.1 j ↔ j = i) : x = q.2 ∨ ∃ i, ∀ j, x ∈ q.1 j ↔ j = i := by
  have hw := h.2.1
  obtain ⟨i, h1, h2, -, h3, h4⟩ := h.elim
  by_cases hxq : x = q.2
  · exact Or.inl hxq
  right
  rcases hx with rfl | ⟨k, hk⟩
  · refine ⟨i, fun j => ⟨fun hj => ?_, fun hj => ?_⟩⟩
    · by_contra hji
      rw [h3 j hji] at hj
      exact hw j hj
    · rw [hj, h2]; exact mem_insert_self _ _
  · refine ⟨k, fun j => ?_⟩
    rw [← hk j]
    by_cases hji : j = i
    · have hxp : x ≠ p.2 := by
        rintro rfl
        exact hw k ((hk k).2 rfl)
      rw [hji, h2, mem_insert, mem_erase]
      tauto
    · rw [h3 j hji]

/-- A vertex of `W` different from the uncovered one lies in exactly one member. -/
lemma once {p₀ p : (ι → Finset α) × α} (hp : Reach H p₀ p) {x : α} (hx : InW H p₀ x) :
    x = p.2 ∨ ∃ i, ∀ j, x ∈ p.1 j ↔ j = i := by
  obtain ⟨c, hc⟩ := hx
  have h : Reach H (c, x) p := hc.symm.trans hp
  induction h with
  | refl => exact Or.inl rfl
  | tail h1 h2 ih => exact once_step h2 (ih (hc.trans h1))

lemma once_unique {p₀ p : (ι → Finset α) × α} (hp : Reach H p₀ p) {x : α} (hx : InW H p₀ x)
    (hne : x ≠ p.2) {i j : ι} (hi : x ∈ p.1 i) (hj : x ∈ p.1 j) : i = j := by
  obtain ⟨k, hk⟩ := (once hp hx).resolve_left hne
  exact ((hk i).1 hi).trans ((hk j).1 hj).symm

/-- The part of a cell outside `W` does not change. -/
lemma cell_const {p₀ p : (ι → Finset α) × α} (hp : Reach H p₀ p) {x : α} (hx : ¬ InW H p₀ x)
    (i : ι) : x ∈ p.1 i ↔ x ∈ p₀.1 i := by
  induction hp with
  | refl => rfl
  | @tail p q h1 h2 ih =>
    rw [← ih]
    obtain ⟨k, -, h4, -, h5, -⟩ := h2.elim
    by_cases hik : i = k
    · have e1 : x ≠ p.2 := by rintro rfl; exact hx (Reach.inW h1)
      have e2 : x ≠ q.2 := by
        rintro rfl; exact hx (Reach.inW (Relation.ReflTransGen.tail h1 h2))
      rw [hik, h4, mem_insert, mem_erase]
      tauto
    · rw [h5 i hik]

/-- An edge that meets `W` contains the constant part of some cell. -/
lemma edge_contains (h3 : ∀ e ∈ H, #e = 3) {p₀ : (ι → Finset α) × α} (hF : Fam H p₀.1)
    (hw : Unc p₀.1 p₀.2) {h : Finset α} (hh : h ∈ H) {x : α} (hx : x ∈ h) (hxW : InW H p₀ x) :
    ∃ i, ∀ y ∈ p₀.1 i, ¬ InW H p₀ y → y ∈ h := by
  obtain ⟨c, hc⟩ := hxW
  obtain ⟨hF', hw'⟩ := hc.valid hF hw
  obtain ⟨i, r, hr, he⟩ := exch1 h3 hF' hw' hh hx
  refine ⟨i, fun y hy hyW => ?_⟩
  have hyc : y ∈ c i := (cell_const hc hyW i).2 hy
  have hs : Step H (c, x) (Function.update c i (insert x ((c i).erase r)), r) :=
    ⟨hF', hw', i, hr, he ▸ hh, rfl⟩
  have hrW : InW H p₀ r := ⟨_, Relation.ReflTransGen.tail hc hs⟩
  rw [he]
  refine mem_insert_of_mem (mem_erase.2 ⟨?_, hyc⟩)
  rintro rfl; exact hyW hrW

/-- Some cell lies completely in `W`. -/
lemma empty_cell (h3 : ∀ e ∈ H, #e = 3) {p₀ : (ι → Finset α) × α} (hF : Fam H p₀.1)
    (hw : Unc p₀.1 p₀.2) {N : Finset α} (hN : IsTransversal H N) (hz : p₀.2 ∈ N)
    (hmin : ∀ S, IsTransversal H S → #N ≤ #S) : ∃ i, ∀ x ∈ p₀.1 i, InW H p₀ x := by
  by_contra hcon
  push Not at hcon
  choose f hf hfW using hcon
  set I : Finset ι := univ.filter fun i => ∀ x ∈ p₀.1 i, x ∈ N → InW H p₀ x with hI
  have hrefl : Reach H p₀ p₀ := Relation.ReflTransGen.refl
  have htr : IsTransversal H (N.filter (fun x => ¬ InW H p₀ x) ∪ I.image f) := by
    intro h hh
    by_cases hW : ∃ x ∈ h, InW H p₀ x
    · obtain ⟨x, hx, hxW⟩ := hW
      obtain ⟨i, hi⟩ := edge_contains h3 hF hw hh hx hxW
      by_cases hiI : i ∈ I
      · exact ⟨f i, hi _ (hf i) (hfW i), mem_union_right _ (mem_image_of_mem _ hiI)⟩
      · have : ∃ y ∈ p₀.1 i, y ∈ N ∧ ¬ InW H p₀ y := by
          by_contra hc
          push Not at hc
          exact hiI (mem_filter.2 ⟨mem_univ _, hc⟩)
        obtain ⟨y, hy, hyN, hyW⟩ := this
        exact ⟨y, hi y hy hyW, mem_union_left _ (mem_filter.2 ⟨hyN, hyW⟩)⟩
    · push Not at hW
      obtain ⟨x, hx, hxN⟩ := hN h hh
      exact ⟨x, hx, mem_union_left _ (mem_filter.2 ⟨hxN, hW x hx⟩)⟩
  have hmeet : ∀ i, ∃ x ∈ p₀.1 i, x ∈ N := fun i => hN _ (hF.mem i)
  choose q hq hqN using hmeet
  have hzW : InW H p₀ p₀.2 := hrefl.inW
  have hIcard : #I ≤ #((N.filter (fun x => InW H p₀ x)).erase p₀.2) := by
    refine card_le_card_of_injOn q ?_ ?_
    · intro i hi
      have hi := (mem_filter.1 (mem_coe.1 hi)).2
      refine mem_coe.2 (mem_erase.2 ⟨?_, mem_filter.2 ⟨hqN i, hi _ (hq i) (hqN i)⟩⟩)
      intro h; exact hw i (h ▸ hq i)
    · intro i hi j hj hij
      have hi := (mem_filter.1 (mem_coe.1 hi)).2
      refine once_unique hrefl (hi _ (hq i) (hqN i)) ?_ (hq i) (hij ▸ hq j)
      intro h; exact hw i (h ▸ hq i)
  have h1 := hmin _ htr
  have h2 := card_union_le (N.filter (fun x => ¬ InW H p₀ x)) (I.image f)
  have h4 : #(I.image f) ≤ #I := card_image_le
  have h5 := card_erase_add_one (mem_filter.2 ⟨hz, hzW⟩ : p₀.2 ∈ N.filter (fun x => InW H p₀ x))
  have h6 : #(N.filter (fun x => InW H p₀ x)) + #(N.filter (fun x => ¬ InW H p₀ x)) = #N :=
    card_filter_add_card_filter_not _
  omega

/-! ### The four-element sets -/

/-- If a property holds at the start of a walk and fails at the end, it is lost in some step. -/
lemma exit_step {β : Type*} {R : β → β → Prop} {a b : β} (h : Relation.ReflTransGen R a b)
    (P : β → Prop) (ha : P a) (hb : ¬ P b) :
    ∃ c d, Relation.ReflTransGen R a c ∧ P c ∧ R c d ∧ ¬ P d := by
  induction h with
  | refl => exact absurd ha hb
  | @tail b c h1 h2 ih =>
    by_cases hPb : P b
    · exact ⟨b, c, h1, hPb, h2, hb⟩
    · exact ih hPb

/-- If the uncovered vertex and a vertex `a ∈ W` of cell `i` lie in an edge `h`, then the rest of
`h` is in cell `i`. -/
lemma key_cell (h3 : ∀ e ∈ H, #e = 3) {p₀ p : (ι → Finset α) × α} (hF : Fam H p₀.1)
    (hw : Unc p₀.1 p₀.2) (hp : Reach H p₀ p) {h : Finset α} (hh : h ∈ H) (hph : p.2 ∈ h) {a : α}
    (hah : a ∈ h) (hap : a ≠ p.2) {i : ι} (hai : a ∈ p.1 i) (haW : InW H p₀ a) {b : α}
    (hb : b ∈ h) (hbp : b ≠ p.2) : b ∈ p.1 i := by
  obtain ⟨hF', hw'⟩ := hp.valid hF hw
  obtain ⟨k, r, hr, he⟩ := exch1 h3 hF' hw' hh hph
  have h1 : a ∈ p.1 k := by
    rw [he] at hah
    exact mem_of_mem_erase ((mem_insert.1 hah).resolve_left hap)
  have h2 : b ∈ p.1 k := by
    rw [he] at hb
    exact mem_of_mem_erase ((mem_insert.1 hb).resolve_left hbp)
  rwa [once_unique hp haW hap hai h1]

/-- The fourth triple. -/
lemma K4_aux (h3 : ∀ e ∈ H, #e = 3) {p₀ : (ι → Finset α) × α} (hF : Fam H p₀.1)
    (hw : Unc p₀.1 p₀.2) {i : ι} (hi : ∀ p, Reach H p₀ p → ∀ x ∈ p.1 i, InW H p₀ x)
    {x y w r : α} (hxy : x ≠ y) (hxw : x ≠ w) (hxr : x ≠ r) (hyw : y ≠ w) (hyr : y ≠ r)
    (hwr : w ≠ r) (h1 : {x, y, w} ∈ H) (h2 : {x, y, r} ∈ H) {p₄ : (ι → Finset α) × α}
    (hp₄ : Reach H p₀ p₄) (hy : p₄.2 = y) (hx : x ∈ p₄.1 i) :
    ∃ p, Reach H p₀ p ∧ ∀ v ∈ p.1 i, insert p.2 ((p.1 i).erase v) ∈ H := by
  have hxW : InW H p₀ x := hi p₄ hp₄ x hx
  have hw4 : w ∈ p₄.1 i :=
    key_cell h3 hF hw hp₄ h1 (by simp [hy]) (a := x) (by simp) (by rw [hy]; exact hxy) hx hxW
      (by simp) (by rw [hy]; exact hyw.symm)
  have hr4 : r ∈ p₄.1 i :=
    key_cell h3 hF hw hp₄ h2 (by simp [hy]) (a := x) (by simp) (by rw [hy]; exact hxy) hx hxW
      (by simp) (by rw [hy]; exact hyr.symm)
  have hcell : p₄.1 i = {x, w, r} := by
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption
    · rw [h3 _ ((hp₄.valid hF hw).1.mem i), card_eq_three.2 ⟨x, w, r, hxw, hxr, hwr, rfl⟩]
  have h4 : ({x, w, r} : Finset α) ∈ H := hcell ▸ (hp₄.valid hF hw).1.mem i
  obtain ⟨K, hKdef⟩ : ∃ K : Finset α, K = {x, y, w, r} := ⟨_, rfl⟩
  have hKcard : #K = 4 := by
    rw [hKdef, card_insert_of_notMem (by simp [hxy, hxw, hxr]),
      card_insert_of_notMem (by simp [hyw, hyr]), card_pair hwr]
  have ey : K.erase y = {x, w, r} := by rw [hKdef]; grind
  have ew : K.erase w = {x, y, r} := by rw [hKdef]; grind
  have er : K.erase r = {x, y, w} := by rw [hKdef]; grind
  have hxK : x ∈ K := by rw [hKdef]; simp
  have hK : ∀ k ∈ K, k ≠ x → K.erase k ∈ H := by
    intro k hk hkx
    rw [hKdef] at hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact absurd rfl hkx
    · rw [ey]; exact h4
    · rw [ew]; exact h2
    · rw [er]; exact h1
  obtain ⟨c, hc⟩ := hxW
  have hw5 : Unc c x := (hc.valid hF hw).2
  obtain ⟨p₅, p₆, h5, ⟨k, hkK, hkx, hk⟩, h56, h6⟩ :=
    exit_step (hp₄.symm.trans hc) (fun p => ∃ k ∈ K, k ≠ x ∧ p.1 i = K.erase k)
      ⟨y, by rw [hKdef]; simp, hxy.symm, by rw [ey]; exact hcell⟩ (by
        rintro ⟨k, -, hkx, hk⟩
        exact hw5 i (by
          have : x ∈ K.erase k := mem_erase.2 ⟨hkx.symm, hxK⟩
          rwa [← hk] at this))
  have hr5 : Reach H p₀ p₅ := hp₄.trans h5
  have hr6 : Reach H p₀ p₆ := Relation.ReflTransGen.tail hr5 h56
  have hu : p₅.2 ∉ K.erase k := by rw [← hk]; exact h56.2.1 i
  obtain ⟨j, hb, he, -, hj, -⟩ := h56.elim
  have hji : j = i := by
    by_contra hne
    exact h6 ⟨k, hkK, hkx, by rw [hj i (Ne.symm hne)]; exact hk⟩
  subst hji
  rw [hk] at hb he
  obtain ⟨hbk, hbK⟩ := mem_erase.1 hb
  -- a third element of `K`
  have third : ∀ a b, ∃ d ∈ K, d ≠ k ∧ d ≠ a ∧ d ≠ b := by
    intro a b
    have : 0 < #(((K.erase k).erase a).erase b) := by
      have e1 := pred_card_le_card_erase (s := K) (a := k)
      have e2 := pred_card_le_card_erase (s := K.erase k) (a := a)
      have e3 := pred_card_le_card_erase (s := (K.erase k).erase a) (a := b)
      omega
    obtain ⟨d, hd⟩ := card_pos.1 this
    simp only [mem_erase] at hd
    exact ⟨d, hd.2.2.2, hd.2.2.1, hd.2.1, hd.1⟩
  by_cases hbx : p₆.2 = x
  · obtain ⟨a, haK, hak, hax, -⟩ := third x x
    obtain ⟨a', haK', hak', hax', haa'⟩ := third x a
    have ha'6 : a' ∈ p₆.1 j := by
      rw [he]
      exact mem_insert_of_mem (mem_erase.2 ⟨by rw [hbx]; exact hax', mem_erase.2 ⟨hak', haK'⟩⟩)
    have hk6 : k ∈ p₆.1 j :=
      key_cell h3 hF hw hr6 (hK a haK hax) (by rw [hbx]; exact mem_erase.2 ⟨hax.symm, hxK⟩)
        (a := a') (mem_erase.2 ⟨haa', haK'⟩) (by rw [hbx]; exact hax') ha'6 (hi _ hr6 _ ha'6)
        (mem_erase.2 ⟨hak.symm, hkK⟩) (by rw [hbx]; exact hkx)
    have hku : k = p₅.2 := by
      rw [he] at hk6
      rcases mem_insert.1 hk6 with h | h
      · exact h
      · exact absurd rfl (mem_erase.1 (mem_erase.1 h).2).1
    have hcell6 : p₆.1 j = K.erase x := by
      rw [he, ← hku, hbx, erase_right_comm, insert_erase (mem_erase.2 ⟨hkx, hkK⟩)]
    refine ⟨p₆, hr6, fun v hv => ?_⟩
    rw [hcell6] at hv ⊢
    obtain ⟨hvx, hvK⟩ := mem_erase.1 hv
    rw [hbx, erase_right_comm, insert_erase (mem_erase.2 ⟨hvx.symm, hxK⟩)]
    exact hK v hvK hvx
  · exfalso
    by_cases huk : p₅.2 = k
    · refine h6 ⟨p₆.2, hbK, hbx, ?_⟩
      rw [he, huk, erase_right_comm, insert_erase (mem_erase.2 ⟨Ne.symm hbk, hkK⟩)]
    · obtain ⟨a, haK, hak, hax, hab⟩ := third x p₆.2
      have hx6 : x ∈ p₆.1 j := by
        rw [he]
        exact mem_insert_of_mem
          (mem_erase.2 ⟨Ne.symm hbx, mem_erase.2 ⟨Ne.symm hkx, hxK⟩⟩)
      have hk6 : k ∈ p₆.1 j :=
        key_cell h3 hF hw hr6 (hK a haK hax) (mem_erase.2 ⟨Ne.symm hab, hbK⟩)
          (a := x) (mem_erase.2 ⟨Ne.symm hax, hxK⟩) (Ne.symm hbx) hx6 (hi _ hr6 _ hx6)
          (mem_erase.2 ⟨Ne.symm hak, hkK⟩) (Ne.symm hbk)
      rw [he] at hk6
      rcases mem_insert.1 hk6 with h | h
      · exact huk h.symm
      · exact (mem_erase.1 (mem_erase.1 h).2).1 rfl

/-- If cell `i` lies in `W`, then we can reach a state in which the uncovered vertex together with
cell `i` forms a four-element set all of whose triples are edges. -/
lemma K4_exists (h3 : ∀ e ∈ H, #e = 3) {p₀ : (ι → Finset α) × α} (hF : Fam H p₀.1)
    (hw : Unc p₀.1 p₀.2) {i : ι} (hi₀ : ∀ x ∈ p₀.1 i, InW H p₀ x) :
    ∃ p, Reach H p₀ p ∧ ∀ v ∈ p.1 i, insert p.2 ((p.1 i).erase v) ∈ H := by
  have hi : ∀ p, Reach H p₀ p → ∀ x ∈ p.1 i, InW H p₀ x := by
    intro p hp x hx
    by_contra hxW
    exact hxW (hi₀ x ((cell_const hp hxW i).1 hx))
  have hcard := h3 _ (hF.mem i)
  obtain ⟨r₀, hr₀⟩ : (p₀.1 i).Nonempty := card_pos.1 (by omega)
  obtain ⟨c, hc⟩ := hi₀ r₀ hr₀
  -- the first change of cell `i`
  obtain ⟨p₁, p₂, h01, hp1, h12, hp2⟩ := exit_step hc (fun p => p.1 i = p₀.1 i) rfl (by
    intro h
    have h' : r₀ ∈ c i := (show c i = p₀.1 i from h) ▸ hr₀
    exact (hc.valid hF hw).2 i h')
  have hr1 : Reach H p₀ p₁ := h01
  have hr2 : Reach H p₀ p₂ := Relation.ReflTransGen.tail h01 h12
  have hw1 : Unc p₁.1 p₁.2 := h12.2.1
  obtain ⟨j, hr, he, heH, hj, -⟩ := h12.elim
  have hji : j = i := by
    by_contra hne
    exact hp2 ((hj i (Ne.symm hne)).trans hp1)
  subst hji
  have hA : #((p₁.1 j).erase p₂.2) = 2 := by
    rw [card_erase_of_mem hr, h3 _ (h12.1.mem j)]
  obtain ⟨x, y, hxy, hAxy⟩ := card_eq_two.1 hA
  have hxA : x ∈ (p₁.1 j).erase p₂.2 := by rw [hAxy]; simp
  have hyA : y ∈ (p₁.1 j).erase p₂.2 := by rw [hAxy]; simp
  obtain ⟨hxr, hx1⟩ := mem_erase.1 hxA
  obtain ⟨hyr, hy1⟩ := mem_erase.1 hyA
  have hxw : x ≠ p₁.2 := fun h => hw1 j (h ▸ hx1)
  have hyw : y ≠ p₁.2 := fun h => hw1 j (h ▸ hy1)
  have hwr : p₁.2 ≠ p₂.2 := fun h => hw1 j (h ▸ hr)
  have hcell2 : p₂.1 j = {p₁.2, x, y} := by rw [he, hAxy]
  have hcell1 : p₁.1 j = {p₂.2, x, y} := by rw [← insert_erase hr, hAxy]
  have t1 : ({x, y, p₁.2} : Finset α) ∈ H := by
    have : ({x, y, p₁.2} : Finset α) = p₂.1 j := by rw [hcell2]; grind
    rw [this]; exact heH
  have t2 : ({x, y, p₂.2} : Finset α) ∈ H := by
    have : ({x, y, p₂.2} : Finset α) = p₁.1 j := by rw [hcell1]; grind
    rw [this]; exact h12.1.mem j
  have hx2 : x ∈ p₂.1 j := by rw [hcell2]; simp
  have hy2 : y ∈ p₂.1 j := by rw [hcell2]; simp
  obtain ⟨c', hc'⟩ := hi p₂ hr2 x hx2
  -- the first moment when `x` or `y` leaves the cell
  obtain ⟨p₃, p₄, h23, ⟨hx3, hy3⟩, h34, hp4⟩ := exit_step (hr2.symm.trans hc')
    (fun p => x ∈ p.1 j ∧ y ∈ p.1 j) ⟨hx2, hy2⟩ (fun h => (hc'.valid hF hw).2 j h.1)
  have hr4 : Reach H p₀ p₄ := Relation.ReflTransGen.tail (hr2.trans h23) h34
  obtain ⟨k, hb, he', -, hk, -⟩ := h34.elim
  have hkj : k = j := by
    by_contra hne
    exact hp4 (by rw [hk j (Ne.symm hne)]; exact ⟨hx3, hy3⟩)
  subst hkj
  have hmem : ∀ a ∈ p₃.1 k, a ≠ p₄.2 → a ∈ p₄.1 k := by
    intro a ha hne
    rw [he']
    exact mem_insert_of_mem (mem_erase.2 ⟨hne, ha⟩)
  by_cases hy4 : p₄.2 = y
  · exact K4_aux h3 hF hw hi hxy hxw hxr hyw hyr hwr t1 t2 hr4 hy4
      (hmem x hx3 (by rw [hy4]; exact hxy))
  · have hx4 : p₄.2 = x := by
      by_contra hx4
      exact hp4 ⟨hmem x hx3 (Ne.symm hx4), hmem y hy3 (Ne.symm hy4)⟩
    have t1' : ({y, x, p₁.2} : Finset α) ∈ H := by rw [insert_comm]; exact t1
    have t2' : ({y, x, p₂.2} : Finset α) ∈ H := by rw [insert_comm]; exact t2
    exact K4_aux h3 hF hw hi hxy.symm hyw hyr hxw hxr hwr t1' t2' hr4 hx4
      (hmem y hy3 (by rw [hx4]; exact hxy.symm))

/-! ### Good vertices -/

/-- The uncovered vertex `w` and cell `i` form a four-element set all of whose triples are edges. -/
def GoodAt (H : Finset (Finset α)) (c : ι → Finset α) (w : α) (i : ι) : Prop :=
  ∀ v ∈ c i, insert w ((c i).erase v) ∈ H

lemma good_other {c : ι → Finset α} (hF : Fam H c) {w : α} (hw : Unc c w) {i : ι}
    (hg : GoodAt H c w i) {v : α} (hv : v ∈ c i) {j : ι} (hj : j ≠ i) : v ∉ c j :=
  (exch2 hF hw hv (hg v hv)).2.2 j hj

/-- No other uncovered vertex can enter the cell of a good vertex. -/
lemma good_block (h3 : ∀ e ∈ H, #e = 3) {c : ι → Finset α} (hF : Fam H c) {w u : α}
    (hw : Unc c w) (hu : Unc c u) (hne : u ≠ w) {i : ι} (hg : GoodAt H c w i) {v : α}
    (hv : v ∈ c i) : insert u ((c i).erase v) ∉ H := by
  intro hh
  obtain ⟨hF', hv', -⟩ := exch2 hF hu hv hh
  have : 0 < #((c i).erase v) := by rw [card_erase_of_mem hv, h3 _ (hF.mem i)]; norm_num
  obtain ⟨a, ha⟩ := card_pos.1 this
  obtain ⟨hav, hac⟩ := mem_erase.1 ha
  have hvw : v ≠ w := by rintro rfl; exact hw i hv
  obtain ⟨k, r, hr, he⟩ := exch1 h3 hF' hv' (hg a hac)
    (mem_insert_of_mem (mem_erase.2 ⟨hav.symm, hv⟩))
  have hwk : w ∈ Function.update c i (insert u ((c i).erase v)) k := by
    have h1 : w ∈ insert w ((c i).erase a) := mem_insert_self _ _
    rw [he] at h1
    exact mem_of_mem_erase ((mem_insert.1 h1).resolve_left hvw.symm)
  by_cases hk : k = i
  · subst hk
    rw [Function.update_self] at hwk
    rcases mem_insert.1 hwk with h | h
    · exact hne h.symm
    · exact hw k (mem_of_mem_erase h)
  · rw [Function.update_of_ne hk] at hwk
    exact hw k hwk

/-- A good vertex stays good along a walk that starts at another uncovered vertex. -/
lemma good_walk (h3 : ∀ e ∈ H, #e = 3) {p₀ p : (ι → Finset α) × α} (hp : Reach H p₀ p) {w : α}
    (hw : Unc p₀.1 w) (hg : ∃ i, GoodAt H p₀.1 w i) (hne : w ≠ p₀.2) :
    Unc p.1 w ∧ (∃ i, GoodAt H p.1 w i) ∧ w ≠ p.2 := by
  induction hp with
  | refl => exact ⟨hw, hg, hne⟩
  | @tail p q _ h2 ih =>
    obtain ⟨h4, ⟨i, hi⟩, h5⟩ := ih
    obtain ⟨j, hb, he, heH, hj, -⟩ := h2.elim
    have hij : i ≠ j := by
      rintro rfl
      exact good_block h3 h2.1 h4 h2.2.1 (Ne.symm h5) hi hb (he ▸ heH)
    refine ⟨fun k hk => ?_, ⟨i, ?_⟩, ?_⟩
    · by_cases hkj : k = j
      · rw [hkj, he] at hk
        rcases mem_insert.1 hk with h | h
        · exact h5 h
        · exact h4 j (mem_of_mem_erase h)
      · rw [hj k hkj] at hk; exact h4 k hk
    · unfold GoodAt
      rw [hj i hij]; exact hi
    · rintro rfl; exact h4 j hb

end Walk

/-- **The decomposition theorem.** Let `H` be a `3`-uniform `τ`-critical hypergraph. There are a
linear family `F ⊆ H` and a family `𝒦` of pairwise disjoint four-element sets, disjoint from the
members of `F`, such that all triples of every `K ∈ 𝒦` are edges of `H`, and every vertex of `H` is
in a member of `F` or of `𝒦`. -/
theorem decomposition {H : Finset (Finset α)} (h3 : ∀ e ∈ H, #e = 3) {t : ℕ}
    (hc : Critical H t) :
    ∃ F 𝒦 : Finset (Finset α), F ⊆ H ∧ Linear F ∧
      (∀ K ∈ 𝒦, #K = 4 ∧ ∀ e ⊆ K, #e = 3 → e ∈ H) ∧
      (∀ K ∈ 𝒦, ∀ K' ∈ 𝒦, K ≠ K' → Disjoint K K') ∧
      (∀ K ∈ 𝒦, ∀ f ∈ F, Disjoint K f) ∧
      H.biUnion id = F.biUnion id ∪ 𝒦.biUnion id := by
  -- a maximal linear family, whose members give the cells
  obtain ⟨G₀, hG₀, hmax₀⟩ := exists_max_image (H.powerset.filter Linear)
    (fun F => #(F.biUnion id)) ⟨∅, by simp [Linear]⟩
  obtain ⟨hG₀H, hG₀l⟩ := mem_filter.1 hG₀
  have hG₀H := mem_powerset.1 hG₀H
  have hfam₀ : Fam H (fun i : G₀ => i.1) := by
    refine ⟨fun i => hG₀H i.2, fun i j hij => hG₀l _ i.2 _ j.2 fun h => hij (Subtype.ext h), ?_⟩
    intro F hF hFl
    have h1 := hmax₀ F (mem_filter.2 ⟨mem_powerset.2 hF, hFl⟩)
    have h2 : (univ : Finset G₀).biUnion (fun i => i.1) = G₀.biUnion id := by
      ext x; simp
    rw [h2]; exact h1
  -- among all such families choose one with the largest number of good vertices
  let gs : (G₀ → Finset α) → Finset α := fun c =>
    (H.biUnion id).filter fun w => Unc c w ∧ ∃ i, GoodAt H c w i
  obtain ⟨c, hcm, hcmax⟩ := exists_max_image
    ((Fintype.piFinset fun _ : G₀ => H).filter (Fam H)) (fun c => #(gs c))
    ⟨_, mem_filter.2 ⟨Fintype.mem_piFinset.2 hfam₀.mem, hfam₀⟩⟩
  have hF : Fam H c := (mem_filter.1 hcm).2
  have hcmax : ∀ c', Fam H c' → #(gs c') ≤ #(gs c) := fun c' hc' =>
    hcmax c' (mem_filter.2 ⟨Fintype.mem_piFinset.2 hc'.mem, hc'⟩)
  -- all uncovered vertices are good
  have hall : ∀ z ∈ H.biUnion id, Unc c z → ∃ i, GoodAt H c z i := by
    intro z hzV hz
    by_contra hbad
    obtain ⟨e, he, hze⟩ := mem_biUnion.1 hzV
    obtain ⟨N, hN, hzN, hNt⟩ := hc.exists_min_mem he hze
    obtain ⟨i, hi⟩ := empty_cell h3 (p₀ := (c, z)) hF hz hN hzN
      (fun S hS => hNt ▸ hc.1.2 S hS)
    obtain ⟨p, hp, hpg⟩ := K4_exists h3 (p₀ := (c, z)) hF hz hi
    obtain ⟨hpF, hpw⟩ := hp.valid hF hz
    have hstay : ∀ w ∈ gs c, Unc p.1 w ∧ (∃ i, GoodAt H p.1 w i) ∧ w ≠ p.2 := by
      intro w hw
      obtain ⟨-, h1, h2⟩ := mem_filter.1 hw
      refine good_walk h3 hp h1 h2 ?_
      rintro rfl; exact hbad h2
    have hpV : p.2 ∈ H.biUnion id := by
      obtain ⟨v, hv⟩ : (p.1 i).Nonempty := card_pos.1 (by rw [h3 _ (hpF.mem i)]; norm_num)
      exact mem_biUnion.2 ⟨_, hpg v hv, mem_insert_self _ _⟩
    have hsub : insert p.2 (gs c) ⊆ gs p.1 := by
      intro w hw
      rcases mem_insert.1 hw with rfl | hw
      · exact mem_filter.2 ⟨hpV, hpw, i, hpg⟩
      · obtain ⟨h1, h2, -⟩ := hstay w hw
        exact mem_filter.2 ⟨(mem_filter.1 hw).1, h1, h2⟩
    have h1 := card_le_card hsub
    rw [card_insert_of_notMem (fun h => (hstay _ h).2.2 rfl)] at h1
    have := hcmax p.1 hpF
    omega
  set D : Finset α := (H.biUnion id).filter (Unc c) with hD
  have hD' : ∀ z ∈ D, z ∈ H.biUnion id ∧ Unc c z := fun z hz => mem_filter.1 hz
  have hex : ∀ z : D, ∃ i, GoodAt H c z.1 i := fun z => hall z.1 (hD' _ z.2).1 (hD' _ z.2).2
  choose g hg using hex
  have hcH : ∀ i, c i ⊆ H.biUnion id := fun i x hx => mem_biUnion.2 ⟨c i, hF.mem i, hx⟩
  refine ⟨(univ.filter fun i => ∀ z, g z ≠ i).image c,
    (univ : Finset D).image fun z => insert z.1 (c (g z)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨i, -, rfl⟩ := mem_image.1 hf
    exact hF.mem i
  · intro f hf f' hf' hne
    obtain ⟨i, -, rfl⟩ := mem_image.1 hf
    obtain ⟨j, -, rfl⟩ := mem_image.1 hf'
    exact hF.lin i j fun h => hne (h ▸ rfl)
  · intro K hK
    obtain ⟨z, -, rfl⟩ := mem_image.1 hK
    have hz := (hD' _ z.2).2
    have hcard : #(insert z.1 (c (g z))) = 4 := by
      rw [card_insert_of_notMem (hz _), h3 _ (hF.mem _)]
    refine ⟨hcard, fun e he hecard => ?_⟩
    have h1 : #(insert z.1 (c (g z)) \ e) = 1 := by
      rw [card_sdiff_of_subset he, hcard, hecard]
    obtain ⟨v, hv⟩ := card_eq_one.1 h1
    have hvK : v ∈ insert z.1 (c (g z)) := (mem_sdiff.1 (hv ▸ mem_singleton_self v)).1
    have he' : e = (insert z.1 (c (g z))).erase v := by
      rw [← sdiff_singleton_eq_erase, ← hv, Finset.sdiff_sdiff_eq_self he]
    rw [he']
    by_cases hvz : v = z.1
    · rw [hvz, erase_insert (hz _)]; exact hF.mem _
    · rw [erase_insert_of_ne (Ne.symm hvz)]
      exact hg z v ((mem_insert.1 hvK).resolve_left hvz)
  · intro K hK K' hK' hne
    obtain ⟨z, -, rfl⟩ := mem_image.1 hK
    obtain ⟨z', -, rfl⟩ := mem_image.1 hK'
    have hz := (hD' _ z.2).2
    have hz' := (hD' _ z'.2).2
    have hzz : z.1 ≠ z'.1 := fun h => hne (by rw [Subtype.ext h])
    have hgg : g z ≠ g z' := by
      intro h
      obtain ⟨v, hv⟩ : (c (g z)).Nonempty := card_pos.1 (by rw [h3 _ (hF.mem _)]; norm_num)
      exact good_block h3 hF hz hz' hzz.symm (hg z) hv (h ▸ hg z' v (h ▸ hv))
    rw [disjoint_left]
    intro x hx hx'
    rcases mem_insert.1 hx with h | h <;> rcases mem_insert.1 hx' with h' | h'
    · exact hzz (h.symm.trans h')
    · exact hz _ (h ▸ h')
    · exact hz' _ (h' ▸ h)
    · exact good_other hF hz (hg z) h (Ne.symm hgg) h'
  · intro K hK f hf
    obtain ⟨z, -, rfl⟩ := mem_image.1 hK
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hf
    have hi := (mem_filter.1 hi).2
    have hz := (hD' _ z.2).2
    rw [disjoint_left]
    intro x hx hx'
    rcases mem_insert.1 hx with h | h
    · exact hz _ (h ▸ hx')
    · exact good_other hF hz (hg z) h (Ne.symm (hi z)) hx'
  · ext x
    constructor
    · intro hx
      by_cases hxc : Unc c x
      · have hxD : x ∈ D := mem_filter.2 ⟨hx, hxc⟩
        exact mem_union_right _ (mem_biUnion.2 ⟨_, mem_image_of_mem _ (mem_univ ⟨x, hxD⟩),
          mem_insert_self _ _⟩)
      · unfold Unc at hxc
        push Not at hxc
        obtain ⟨i, hi⟩ := hxc
        by_cases hgi : ∃ z, g z = i
        · obtain ⟨z, hz⟩ := hgi
          exact mem_union_right _ (mem_biUnion.2 ⟨_, mem_image_of_mem _ (mem_univ z),
            mem_insert_of_mem (by rw [hz]; exact hi)⟩)
        · push Not at hgi
          exact mem_union_left _ (mem_biUnion.2 ⟨c i,
            mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hgi⟩), hi⟩)
    · intro hx
      rcases mem_union.1 hx with hx | hx
      · obtain ⟨f, hf, hxf⟩ := mem_biUnion.1 hx
        obtain ⟨i, -, rfl⟩ := mem_image.1 hf
        exact hcH i hxf
      · obtain ⟨K, hK, hxK⟩ := mem_biUnion.1 hx
        obtain ⟨z, -, rfl⟩ := mem_image.1 hK
        rcases mem_insert.1 hxK with h | h
        · rw [h]; exact (hD' _ z.2).1
        · exact hcH _ h

end SP
