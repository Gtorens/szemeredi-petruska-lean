module

public import SzemerediPetruska.Main
public import SzemerediPetruska.GraphExtremal

/-!
# The critical hypergraphs with the largest number of vertices

`SP.extremal`: a `3`-uniform `τ`-critical hypergraph `H` with `τ(H) = t` and exactly
`(t + 2).choose 2` vertices is `K_{t+1}⁺`, or `t = 2` and `H` is `(2K₂)⁺`, or `t = 3` and `H` is `C₅⁺`.
Here `Δ⁺` is the hypergraph that arises from a graph `Δ` when every edge is enlarged by a new vertex
of its own.
-/

@[expose] public section

namespace SP

open Finset
open scoped Classical

variable {α β : Type*} [DecidableEq α]

/-- `H` is isomorphic to `Δ⁺`: there is an injective map `φ` from the vertices and the edges of the
graph `Δ` to the vertices of `H` such that the edges of `H` are the triples
`{φ u, φ v, φ (uv)}`, where `uv` is an edge of `Δ`. -/
def IsPlus (H : Finset (Finset α)) (Δ : SimpleGraph β) : Prop :=
  ∃ φ : β ⊕ Δ.edgeSet → α, Function.Injective φ ∧
    ∀ e, e ∈ H ↔ ∃ (u v : β) (h : Δ.Adj u v),
      e = {φ (Sum.inl u), φ (Sum.inl v), φ (Sum.inr ⟨s(u, v), h⟩)}

/-- Every member `f` of `F` has a vertex `y f` that lies in no other member, and different members
have different pairs `f.erase (y f)`. -/
structure Pairs (F : Finset (Finset α)) (y : Finset α → α) : Prop where
  mem : ∀ f ∈ F, y f ∈ f
  own : ∀ f ∈ F, ∀ g ∈ F, y f ∈ g → g = f
  inj : Set.InjOn (pairOf y) F
  two : ∀ f ∈ F, #(pairOf y f) = 2

lemma pair_eq {a b c d : α} (h : ({a, b} : Finset α) = {c, d}) :
    a = c ∧ b = d ∨ a = d ∧ b = c := by
  have := congrArg (fun s : Finset α => (s : Set α)) h
  simp only [coe_insert, coe_singleton] at this
  exact Set.pair_eq_pair_iff.1 this

namespace Pairs

variable {F : Finset (Finset α)} {y : Finset α → α}

/-- The graph of the pairs. -/
abbrev graph (F : Finset (Finset α)) (y : Finset α → α) :
    SimpleGraph ((F.image (pairOf y)).biUnion id) := pairGraph (F.image (pairOf y))

lemma apex (h : Pairs F y) {f g : Finset α} (hf : f ∈ F) (hg : g ∈ F) : y f ∉ pairOf y g := by
  intro hy
  obtain ⟨h1, h2⟩ := mem_erase.1 hy
  exact h1 (by rw [h.own f hf g hg h2])

lemma insert_apex (h : Pairs F y) {f : Finset α} (hf : f ∈ F) : insert (y f) (pairOf y f) = f :=
  insert_erase (h.mem f hf)

/-- If the graph of the pairs is `Δ`, then the hypergraph is `Δ⁺`. -/
lemma isPlus (h : Pairs F y) {Δ : SimpleGraph β} (f : β → α) (hf : Function.Injective f)
    (hadj : ∀ u v, Δ.Adj u v ↔ u ≠ v ∧ ({f u, f v} : Finset α) ∈ F.image (pairOf y))
    (hvert : ∀ b, ∃ g ∈ F, f b ∈ pairOf y g)
    (hsurj : ∀ g ∈ F, ∀ x ∈ pairOf y g, ∃ b, f b = x) : IsPlus F Δ := by
  have hI : ∀ p ∈ F.image (pairOf y), ∃ g ∈ F, pairOf y g = p := fun p hp => mem_image.1 hp
  choose! I hIF hIp using hI
  let ends : Sym2 β → Finset α := Sym2.lift ⟨fun u v => {f u, f v}, fun u v => pair_comm _ _⟩
  have hends : ∀ e : Δ.edgeSet, ends e.1 ∈ F.image (pairOf y) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact ((hadj u v).1 he).2
  have hne : ∀ (u : β) (e : Δ.edgeSet), y (I (ends e.1)) ≠ f u := by
    intro u e hu
    obtain ⟨g, hg, hug⟩ := hvert u
    exact h.apex (hIF _ (hends e)) hg (hu ▸ hug)
  have h3 : ∀ a b c : α, ({a, b, c} : Finset α) = insert c {a, b} := by
    intro a b c
    ext x
    simp only [mem_insert, mem_singleton]
    tauto
  refine ⟨Sum.elim f fun e => y (I (ends e.1)), ?_, ?_⟩
  · rintro (u | e) (v | e') huv
    · exact congrArg _ (hf huv)
    · exact absurd huv.symm (hne u e')
    · exact absurd huv (hne v e)
    · have h1 : I (ends e.1) = I (ends e'.1) :=
        h.own _ (hIF _ (hends e')) _ (hIF _ (hends e)) (by
          have := h.mem _ (hIF _ (hends e))
          have huv : y (I (ends e.1)) = y (I (ends e'.1)) := huv
          rwa [huv] at this)
      have h2 : ends e.1 = ends e'.1 := by
        rw [← hIp _ (hends e), ← hIp _ (hends e'), h1]
      refine congrArg _ (Subtype.ext ?_)
      obtain ⟨e, he⟩ := e
      obtain ⟨e', he'⟩ := e'
      induction e using Sym2.ind with
      | _ a b =>
        induction e' using Sym2.ind with
        | _ c d =>
          rcases pair_eq h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · change s(a, b) = s(c, d)
            rw [show a = c from hf h3, show b = d from hf h4]
          · change s(a, b) = s(c, d)
            rw [show a = d from hf h3, show b = c from hf h4]
            exact Sym2.eq_swap
  · intro e
    constructor
    · intro he
      obtain ⟨a, b, hab, hp⟩ := card_eq_two.1 (h.two e he)
      obtain ⟨u, rfl⟩ := hsurj e he a (hp ▸ by simp)
      obtain ⟨v, rfl⟩ := hsurj e he b (hp ▸ by simp)
      have hm : ({f u, f v} : Finset α) ∈ F.image (pairOf y) := hp ▸ mem_image_of_mem _ he
      refine ⟨u, v, (hadj u v).2 ⟨fun h => hab (congrArg f h), hm⟩, ?_⟩
      have h1 : I {f u, f v} = e := h.inj (hIF _ hm) he ((hIp _ hm).trans hp.symm)
      change e = {f u, f v, y (I {f u, f v})}
      rw [h1, h3, ← hp, h.insert_apex he]
    · rintro ⟨u, v, huv, rfl⟩
      have hm := ((hadj u v).1 huv).2
      change {f u, f v, y (I {f u, f v})} ∈ F
      have h1 := h.insert_apex (hIF _ hm)
      rw [hIp _ hm] at h1
      have h2 : ({f u, f v, y (I {f u, f v})} : Finset α) = I {f u, f v} := by
        rw [h3, h1]
      rw [h2]
      exact hIF _ hm

/-- An isomorphism of the graph of the pairs with `Δ` shows that the hypergraph is `Δ⁺`. -/
lemma isPlus_iso (h : Pairs F y) {Δ : SimpleGraph β}
    (e : (graph F y).induce (graph F y).support ≃g Δ) : IsPlus F Δ := by
  refine h.isPlus (fun b => (e.symm b).1.1) ?_ ?_ ?_ ?_
  · intro a b hab
    exact e.symm.injective (Subtype.ext (Subtype.ext hab))
  · intro u v
    rw [← e.symm.map_rel_iff]
    change (graph F y).Adj _ _ ↔ _
    rw [pairGraph_adj]
    exact and_congr_left fun _ => not_congr
      ⟨fun h => e.symm.injective (Subtype.ext h), fun h => congrArg (fun b => (e.symm b).1) h⟩
  · intro b
    obtain ⟨p, hp, hb⟩ := mem_biUnion.1 (e.symm b).1.2
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hp
    exact ⟨g, hg, hb⟩
  · intro g hg x hx
    have hx' : x ∈ (F.image (pairOf y)).biUnion id :=
      mem_biUnion.2 ⟨_, mem_image_of_mem _ hg, hx⟩
    have hs : (⟨x, hx'⟩ : (F.image (pairOf y)).biUnion id) ∈ (graph F y).support := by
      rw [pairGraph_support]
      · trivial
      · intro p hp
        obtain ⟨g, hg, rfl⟩ := mem_image.1 hp
        exact h.two g hg
    exact ⟨e ⟨⟨x, hx'⟩, hs⟩, by simp⟩

/-- A transversal of the hypergraph gives a vertex cover of the graph of the pairs. -/
lemma cover (h : Pairs F y) {S : Finset α} (hS : ∀ f ∈ F, ∃ x ∈ f, x ∈ S) :
    ∃ D : Finset ((F.image (pairOf y)).biUnion id),
      (∀ u v, (graph F y).Adj u v → u ∈ D ∨ v ∈ D) ∧ #D ≤ #S := by
  rcases isEmpty_or_nonempty α with hα | hα
  · exact ⟨∅, fun u => (IsEmpty.false u.1).elim, by simp⟩
  have hq : ∀ f ∈ F, ∃ q, q ∈ pairOf y f := fun f hf => card_pos.1 (by rw [h.two f hf]; omega)
  choose! q hq using hq
  let g : α → α := fun x => if hx : ∃ f ∈ F, y f = x then q hx.choose else x
  have hg : ∀ f ∈ F, ∀ x ∈ f, g x ∈ pairOf y f := by
    intro f hf x hx
    by_cases hx' : ∃ f' ∈ F, y f' = x
    · have h1 := hx'.choose_spec
      have h2 : f = hx'.choose := h.own _ h1.1 f hf (h1.2.symm ▸ hx)
      have h3 : g x = q hx'.choose := dite_eq_left hx'
      rw [h3, ← h2]
      exact hq f hf
    · have h3 : g x = x := dite_eq_right hx'
      rw [h3]
      exact mem_erase.2 ⟨fun h => hx' ⟨f, hf, h.symm⟩, hx⟩
  refine ⟨univ.filter fun v => v.1 ∈ S.image g, ?_, ?_⟩
  · intro u v huv
    obtain ⟨f, hf, hp⟩ := mem_image.1 huv.2
    obtain ⟨x, hxf, hxS⟩ := hS f hf
    have h1 := hg f hf x hxf
    rw [hp, mem_insert, mem_singleton] at h1
    have h2 := mem_image_of_mem g hxS
    rcases h1 with h1 | h1
    · exact Or.inl (mem_filter.2 ⟨mem_univ _, h1 ▸ h2⟩)
    · exact Or.inr (mem_filter.2 ⟨mem_univ _, h1 ▸ h2⟩)
  · refine (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn).trans
      (card_image_le (s := S) (f := g))
    intro v hv
    exact (mem_filter.1 (mem_coe.1 hv)).2

end Pairs

/-- If a subfamily of a critical hypergraph has no smaller transversals, it is everything. -/
lemma Critical.eq_of_subset {H F : Finset (Finset α)} {t : ℕ} (hc : Critical H t) (hF : F ⊆ H)
    (h : ∀ S : Finset α, (∀ f ∈ F, ∃ x ∈ f, x ∈ S) → t ≤ #S) : F = H := by
  refine hF.antisymm fun e he => ?_
  by_contra hne
  obtain ⟨S, hS, hlt⟩ := hc.2 e he
  have := h S fun f hf => hS f (mem_erase.2 ⟨fun h => hne (h ▸ hf), hF hf⟩)
  omega

/-- The structure of a critical hypergraph with the largest number of vertices, up to the
description of the graph of the pairs. -/
lemma extremal_pairs {H : Finset (Finset α)} (h3 : ∀ e ∈ H, #e = 3) {t : ℕ} (hc : Critical H t)
    (hV : #(H.biUnion id) = (t + 2).choose 2) :
    ∃ (F : Finset (Finset α)) (y : Finset α → α), F ⊆ H ∧ Pairs F y ∧ Ext (Pairs.graph F y) t := by
  have hpos : 0 < (t + 2).choose 2 := Nat.choose_pos (by omega)
  have : Nonempty α := by
    obtain ⟨x, -⟩ := card_pos.1 (hV ▸ hpos)
    exact ⟨x⟩
  obtain ⟨F, 𝒦, hFH, hFl, hK, hKd, hKF, hU⟩ := decomposition h3 hc
  have hb := linear_part_bound h3 hc hFH hFl hK hKd hKF
  have h2u : 2 * #𝒦 ≤ t := by
    obtain ⟨S, hS, hSt⟩ := hc.1.1
    have : #(S ∩ F.biUnion id) + 2 * #𝒦 ≤ #S := by
      refine count_inter (fun K hK' => (hK K hK').1) hKd ?_
        fun K hK' e he hecard => hS e ((hK K hK').2 e he hecard)
      intro K hK'
      rw [disjoint_biUnion_right]
      exact fun f hf => hKF K hK' f hf
    omega
  have h4 : #(𝒦.biUnion id) ≤ #𝒦 * 4 :=
    card_biUnion_le_card_mul _ _ _ fun K hK' => ((hK K hK').1).le
  have h7 := card_union_le (F.biUnion id) (𝒦.biUnion id)
  rw [← hU, hV] at h7
  have hK0 : #𝒦 = 0 := by
    by_contra h0
    have h5 := choose_two_mul (t - 2 * #𝒦)
    have h6 := choose_two_mul t
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h2u
    have h8 : t - 2 * #𝒦 = r := by omega
    rw [h8] at h5 hb
    have h9 : 1 ≤ #𝒦 := by omega
    subst hr
    nlinarith
  obtain ⟨F₀, y, hF₀, hF₀U, h1, h2, hinj, h2c, hprop⟩ :=
    linear_part_pairs h3 hc hFH hFl hK hKd hKF
  have hP : Pairs F₀ y := ⟨h1, h2, hinj, h2c⟩
  rw [hK0, Nat.mul_zero, Nat.sub_zero] at hprop
  have hE : ∀ e ∈ F₀.image (pairOf y), #e = 2 := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := mem_image.1 he
    exact h2c f hf
  refine ⟨F₀, y, hF₀.trans hFH, hP, graph_extremal_verts t _ (pairGraph_prop hprop) ?_⟩
  have h10 := linear_part_card hF₀U hinj
  have h11 : _ ≤ (Pairs.graph F₀ y).edgeSet.ncard := pairGraph_edges hE
  have h12 : (Pairs.graph F₀ y).support.ncard = _ := pairGraph_card hE
  have h13 : (Pairs.graph F₀ y).edgeSet.ncard = #(Pairs.graph F₀ y).edgeFinset := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have h14 : (Pairs.graph F₀ y).support.ncard = #(verts (Pairs.graph F₀ y)) := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    rw [mem_support_iff, mem_coe]
  have h15 : #(Pairs.graph F₀ y).edgeFinset + #(verts (Pairs.graph F₀ y)) ≤ _ :=
    graph_bound_verts t _ (pairGraph_prop hprop)
  rw [card_eq_zero.1 hK0] at h7
  simp only [biUnion_empty, card_empty, add_zero] at h7
  change #(Pairs.graph F₀ y).edgeFinset + #(verts (Pairs.graph F₀ y)) = _
  omega

/-! ### Stars with at least two leaves do not occur -/

/-- Every member of `F` contains exactly one point of `C`, two different members have no common point
outside `C`, and every point of `C` lies in at least `s` members. -/
structure StarSys (F : Finset (Finset α)) (C : Finset α) (s : ℕ) : Prop where
  cen : ∀ f ∈ F, ∃ c ∈ C, c ∈ f
  one : ∀ f ∈ F, ∀ c ∈ C, ∀ c' ∈ C, c ∈ f → c' ∈ f → c = c'
  sep : ∀ f ∈ F, ∀ g ∈ F, f ≠ g → ∀ x ∈ f, x ∈ g → x ∈ C
  deg : ∀ c ∈ C, s ≤ #(F.filter fun f => c ∈ f)

namespace StarSys

variable {F : Finset (Finset α)} {C S : Finset α} {s : ℕ}

lemma unique (h : StarSys F C s) {c c' x : α} (hc : c ∈ C) (hc' : c' ∈ C)
    (h1 : ∃ f ∈ F, c ∈ f ∧ x ∈ f) (h2 : ∃ f ∈ F, c' ∈ f ∧ x ∈ f) : c = c' := by
  obtain ⟨f, hf, hcf, hxf⟩ := h1
  obtain ⟨g, hg, hcg, hxg⟩ := h2
  by_cases hfg : f = g
  · subst hfg; exact h.one f hf c hc c' hc' hcf hcg
  · have hx := h.sep f hf g hg hfg x hxf hxg
    exact (h.one f hf c hc x hx hcf hxf).trans (h.one g hg x hx c' hc' hxg hcg)

lemma count (h : StarSys F C s) (hs : 2 ≤ s) {f : Finset α} (hf : f ∈ F) {c : α} (hc : c ∈ C)
    (hcf : c ∈ f) (hSf : Disjoint S f) (hS : ∀ g ∈ F, g ≠ f → ∃ x ∈ g, x ∈ S) {w : α}
    (hwS : w ∈ S) (hwC : w ∉ C) (hw : ∀ g ∈ F, c ∈ g → g ≠ f → w ∉ g) : #C + s ≤ #S + 1 := by
  rw [disjoint_left] at hSf
  let R : α → Finset α := fun c' => (S.erase w).filter fun x => ∃ g ∈ F, c' ∈ g ∧ x ∈ g
  have h1 : s ≤ #(R c) + 1 := by
    have h2 : #((F.filter fun g => c ∈ g).erase f) + 1 = #(F.filter fun g => c ∈ g) :=
      card_erase_add_one (mem_filter.2 ⟨hf, hcf⟩)
    have h3 := h.deg c hc
    have : Nonempty α := ⟨c⟩
    choose! x hxg hxS using hS
    have h4 : #((F.filter fun g => c ∈ g).erase f) ≤ #(R c) := by
      refine card_le_card_of_injOn x ?_ ?_
      · intro g hg
        obtain ⟨hgf, hg⟩ := mem_erase.1 (mem_coe.1 hg)
        obtain ⟨hg, hcg⟩ := mem_filter.1 hg
        refine mem_coe.2 (mem_filter.2 ⟨mem_erase.2 ⟨?_, hxS g hg hgf⟩, g, hg, hcg, hxg g hg hgf⟩)
        rintro hxw
        exact hw g hg hcg hgf (hxw ▸ hxg g hg hgf)
      · intro g hg g' hg' hxx
        obtain ⟨hgf, hg⟩ := mem_erase.1 (mem_coe.1 hg)
        obtain ⟨hg, hcg⟩ := mem_filter.1 hg
        obtain ⟨hgf', hg'⟩ := mem_erase.1 (mem_coe.1 hg')
        obtain ⟨hg', hcg'⟩ := mem_filter.1 hg'
        by_contra hne
        have hx := h.sep g hg g' hg' hne (x g) (hxg g hg hgf) (hxx ▸ hxg g' hg' hgf')
        have hcx := h.one g hg c hc (x g) hx hcg (hxg g hg hgf)
        exact hSf (hxS g hg hgf) (hcx ▸ hcf)
    omega
  have h2 : ∀ c' ∈ C.erase c, 1 ≤ #(R c') := by
    intro c' hc'
    obtain ⟨hne, hc'⟩ := mem_erase.1 hc'
    have h3 : 1 < #(F.filter fun g => c' ∈ g) := lt_of_lt_of_le hs (h.deg c' hc')
    obtain ⟨g₁, hg₁, g₂, hg₂, h12⟩ := one_lt_card.1 h3
    obtain ⟨g, hg, hwg⟩ : ∃ g ∈ F.filter fun g => c' ∈ g, w ∉ g := by
      by_contra hcon
      push Not at hcon
      exact hwC (h.sep g₁ (mem_filter.1 hg₁).1 g₂ (mem_filter.1 hg₂).1 h12 w (hcon _ hg₁)
        (hcon _ hg₂))
    obtain ⟨hg, hcg⟩ := mem_filter.1 hg
    have hgf : g ≠ f := by
      rintro rfl
      exact hne (h.one g hg c' hc' c hc hcg hcf)
    obtain ⟨x, hxg, hxS⟩ := hS g hg hgf
    exact card_pos.2 ⟨x, mem_filter.2 ⟨mem_erase.2 ⟨fun h => hwg (h ▸ hxg), hxS⟩, g, hg, hcg, hxg⟩⟩
  have h3 : #(C.biUnion R) = ∑ c' ∈ C, #(R c') := by
    refine card_biUnion fun a ha b hb hab => disjoint_left.2 fun x hx hx' => ?_
    exact hab (h.unique ha hb (mem_filter.1 hx).2 (mem_filter.1 hx').2)
  have h4 : #(C.biUnion R) ≤ #(S.erase w) :=
    card_le_card (biUnion_subset.2 fun c' _ => filter_subset _ _)
  have h5 := card_erase_add_one hwS
  have h6 := card_erase_add_one hc
  have h7 := add_sum_erase C (fun c' => #(R c')) hc
  have h8 : #(C.erase c) ≤ ∑ c' ∈ C.erase c, #(R c') := by
    have := card_nsmul_le_sum (C.erase c) (fun c' => #(R c')) 1 h2
    simpa using this
  omega

lemma absurd {H : Finset (Finset α)} (h : StarSys F C s) (h3 : ∀ e ∈ H, #e = 3) {t : ℕ}
    (hc : Critical H t) (hF : F ⊆ H) (hs : 2 ≤ s) (hC : 2 ≤ #C) (ht : t + 1 = #C + s) : False := by
  obtain ⟨e, he, heC⟩ : ∃ e ∈ H, ∀ x ∈ e, x ∉ C := by
    by_contra hcon
    push Not at hcon
    have := hc.1.2 C hcon
    omega
  have heF : e ∉ F := by
    intro heF
    obtain ⟨c, hc, hce⟩ := h.cen e heF
    exact heC c hce hc
  have near : ∀ c ∈ C, ∀ f ∈ F, c ∈ f → ∃ v ∈ e, ∃ g ∈ F, c ∈ g ∧ g ≠ f ∧ v ∈ g := by
    intro c hcC f hf hcf
    by_contra hcon
    push Not at hcon
    obtain ⟨S, hSc, hSf, hS⟩ := hc.exists_miss (hF hf)
    obtain ⟨w, hwe, hwS⟩ := hS e he fun h => heF (h ▸ hf)
    have := h.count hs hf hcC hcf hSf (fun g hg hgf => hS g (hF hg) hgf) hwS (heC w hwe)
      (hcon w hwe)
    omega
  let R : α → Finset α := fun c => e.filter fun x => ∃ g ∈ F, c ∈ g ∧ x ∈ g
  have two : ∀ c ∈ C, 2 ≤ #(R c) := by
    intro c hcC
    obtain ⟨f, hf⟩ := card_pos.1 (lt_of_lt_of_le (by omega : 0 < s) (h.deg c hcC))
    obtain ⟨hf, hcf⟩ := mem_filter.1 hf
    obtain ⟨v, hv, g, hg, hcg, -, hvg⟩ := near c hcC f hf hcf
    obtain ⟨v', hv', g', hg', hcg', hne, hvg'⟩ := near c hcC g hg hcg
    refine one_lt_card.2 ⟨v, mem_filter.2 ⟨hv, g, hg, hcg, hvg⟩, v',
      mem_filter.2 ⟨hv', g', hg', hcg', hvg'⟩, ?_⟩
    rintro rfl
    exact heC v hv (h.sep g hg g' hg' hne.symm v hvg hvg')
  obtain ⟨c, hcC, c', hcC', hcc⟩ := one_lt_card.1 hC
  have h4 : Disjoint (R c) (R c') := by
    rw [disjoint_left]
    intro x hx hx'
    exact hcc (h.unique hcC hcC' (mem_filter.1 hx).2 (mem_filter.1 hx').2)
  have h5 : R c ∪ R c' ⊆ e := union_subset (filter_subset _ _) (filter_subset _ _)
  have h6 := card_le_card h5
  rw [card_union_of_disjoint h4, h3 e he] at h6
  have h7 := two c hcC
  have h8 := two c' hcC'
  omega

end StarSys

/-- If the graph of the pairs consists of stars, the hypergraph is a system of stars. -/
lemma Pairs.starSys {F : Finset (Finset α)} {y : Finset α → α} (h : Pairs F y) {s : ℕ}
    {A : Finset ((F.image (pairOf y)).biUnion id)} (hA : IsStars (Pairs.graph F y) A s) :
    StarSys F (A.image Subtype.val) s := by
  -- the pair of a member is an edge of the graph
  have pr : ∀ f ∈ F, ∃ c ∈ A, ∃ v, (Pairs.graph F y).Adj c v ∧ pairOf y f = {c.1, v.1} := by
    intro f hf
    obtain ⟨a, b, hab, hp⟩ := card_eq_two.1 (h.two f hf)
    have hm := mem_image_of_mem (pairOf y) hf
    let a' : (F.image (pairOf y)).biUnion id := ⟨a, mem_biUnion.2 ⟨_, hm, by simp [hp]⟩⟩
    let b' : (F.image (pairOf y)).biUnion id := ⟨b, mem_biUnion.2 ⟨_, hm, by simp [hp]⟩⟩
    have hadj : (Pairs.graph F y).Adj a' b' :=
      ⟨fun h => hab (congrArg Subtype.val h), by rw [← hp]; exact hm⟩
    rcases hA.edge a' b' hadj with h1 | h1
    · exact ⟨a', h1, b', hadj, hp⟩
    · exact ⟨b', h1, a', hadj.symm, by rw [hp, pair_comm]⟩
  -- the points of `C` that lie in a member lie in its pair
  have inp : ∀ f ∈ F, ∀ x : (F.image (pairOf y)).biUnion id, x.1 ∈ f → x.1 ∈ pairOf y f := by
    intro f hf x hx
    refine mem_erase.2 ⟨fun hxy => ?_, hx⟩
    obtain ⟨p, hp, hxp⟩ := mem_biUnion.1 x.2
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hp
    exact h.apex hf hg (hxy ▸ hxp)
  have cenu : ∀ f ∈ F, ∀ c ∈ A, ∀ c' ∈ A, c.1 ∈ f → c'.1 ∈ f → c = c' := by
    intro f hf c hc c' hc' hcf hcf'
    obtain ⟨d, hd, v, hdv, hp⟩ := pr f hf
    have hv := (hA.leaf d hd v hdv).1
    have key : ∀ x ∈ A, x.1 ∈ f → x = d := by
      intro x hx hxf
      have h1 := inp f hf x hxf
      rw [hp, mem_insert, mem_singleton] at h1
      rcases h1 with h1 | h1
      · exact Subtype.ext h1
      · exact absurd hx ((Subtype.ext h1 : x = v) ▸ hv)
    rw [key c hc hcf, key c' hc' hcf']
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨d, hd, v, hdv, hp⟩ := pr f hf
    exact ⟨d.1, mem_image_of_mem _ hd, mem_of_mem_erase (hp ▸ by simp : d.1 ∈ pairOf y f)⟩
  · intro f hf c hc c' hc' hcf hcf'
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hc
    obtain ⟨d', hd', rfl⟩ := mem_image.1 hc'
    rw [cenu f hf d hd d' hd' hcf hcf']
  · intro f hf g hg hfg x hxf hxg
    by_contra hx
    have h1 : x ∈ pairOf y f := mem_erase.2
      ⟨fun hxy => hfg (h.own f hf g hg (hxy ▸ hxg)).symm, hxf⟩
    have h2 : x ∈ pairOf y g := mem_erase.2
      ⟨fun hxy => hfg (h.own g hg f hf (hxy ▸ hxf)), hxg⟩
    obtain ⟨d, hd, v, hdv, hp⟩ := pr f hf
    obtain ⟨d', hd', v', hdv', hp'⟩ := pr g hg
    rw [hp, mem_insert, mem_singleton] at h1
    rw [hp', mem_insert, mem_singleton] at h2
    have h1 := h1.resolve_left fun h => hx (h ▸ mem_image_of_mem _ hd)
    have h2 := h2.resolve_left fun h => hx (h ▸ mem_image_of_mem _ hd')
    have hvv : v = v' := Subtype.ext (h1.symm.trans h2)
    subst hvv
    have hdd := (hA.leaf d hd v hdv).2 d' hdv'.symm
    subst hdd
    exact hfg (h.inj hf hg (hp.trans hp'.symm))
  · intro c' hc'
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hc'
    rw [← hA.deg c hc]
    have hI : ∀ v ∈ nb (Pairs.graph F y) c, ∃ f ∈ F, pairOf y f = {c.1, v.1} :=
      fun v hv => mem_image.1 (mem_nb.1 hv).2
    choose! I hIF hIp using hI
    refine card_le_card_of_injOn I ?_ ?_
    · intro v hv
      refine mem_coe.2 (mem_filter.2 ⟨hIF v hv, ?_⟩)
      exact mem_of_mem_erase (by rw [← pairOf, hIp v hv]; simp : c.1 ∈ (I v).erase (y (I v)))
    · intro v hv v' hv' hvv
      have h1 : ({c.1, v.1} : Finset α) = {c.1, v'.1} := by rw [← hIp v hv, ← hIp v' hv', hvv]
      rcases pair_eq h1 with ⟨-, h2⟩ | ⟨h2, h3⟩
      · exact Subtype.ext h2
      · exact Subtype.ext (h3.trans h2)

/-- **The extremal hypergraphs.** Let `H` be a `3`-uniform `τ`-critical hypergraph with `τ(H) = t`
and with exactly `(t + 2).choose 2` vertices (the vertices are the elements of the edges). Then `H` is
isomorphic to `K_{t+1}⁺`, or `t = 2` and `H` is isomorphic to `(2K₂)⁺`, or `t = 3` and `H` is
isomorphic to `C₅⁺`. The graph `starForest 2 1` consists of two disjoint edges. -/
theorem extremal {H : Finset (Finset α)} (h3 : ∀ e ∈ H, #e = 3) {t : ℕ} (hc : Critical H t)
    (hV : #(H.biUnion id) = (t + 2).choose 2) :
    IsPlus H (⊤ : SimpleGraph (Fin (t + 1))) ∨ (t = 2 ∧ IsPlus H (starForest 2 1)) ∨
      (t = 3 ∧ IsPlus H (SimpleGraph.cycleGraph 5)) := by
  obtain ⟨F, y, hF, hP, hE⟩ := extremal_pairs h3 hc hV
  have key : (∀ D, (∀ u v, (Pairs.graph F y).Adj u v → u ∈ D ∨ v ∈ D) → t ≤ #D) → F = H := by
    intro hD
    refine hc.eq_of_subset hF fun S hS => ?_
    obtain ⟨D, h1, h2⟩ := hP.cover hS
    exact (hD D h1).trans h2
  have compl : IsCompl (Pairs.graph F y) → #(verts (Pairs.graph F y)) = t + 1 →
      IsPlus H (⊤ : SimpleGraph (Fin (t + 1))) := by
    intro h4 h5
    obtain ⟨e⟩ := iso_compl h4 h5
    exact key (fun D hD => compl_cover h4 h5 hD) ▸ hP.isPlus_iso e
  rcases hE with ⟨h4, h5⟩ | ⟨rfl, h5⟩ | ⟨A, s, h4, h5, h6, h7, h8⟩
  · exact Or.inl (compl h4 h5)
  · obtain ⟨e⟩ := iso_c5 h5
    exact Or.inr (Or.inr ⟨rfl, key (fun D hD => c5_cover h5 hD) ▸ hP.isPlus_iso e⟩)
  · rcases Nat.lt_or_ge s 2 with hs | hs
    · obtain rfl : s = 1 := by omega
      rcases Nat.lt_or_ge #A 2 with hA | hA
      · obtain ⟨h9, h10⟩ := star_compl h4 (by omega)
        exact Or.inl (compl h9 (by omega))
      · have hA2 : #A = 2 := by omega
        have ht : t = 2 := by omega
        subst ht
        have h9 := iso_stars h4 h5
        rw [hA2] at h9
        obtain ⟨e⟩ := h9
        refine Or.inr (Or.inl ⟨rfl, key (fun D hD => ?_) ▸ hP.isPlus_iso e⟩)
        exact hA2 ▸ h4.cover h5 hD
    · refine ((hP.starSys h4).absurd h3 hc hF hs ?_ ?_).elim
      · rw [card_image_of_injective _ Subtype.val_injective]; omega
      · rw [card_image_of_injective _ Subtype.val_injective]; omega

end SP
