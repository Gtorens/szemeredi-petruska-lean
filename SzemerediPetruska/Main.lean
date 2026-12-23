module

public import SzemerediPetruska.Graph
public import SzemerediPetruska.Decomp

/-!
# The bound for `τ`-critical `3`-uniform hypergraphs

`SP.main`: a `3`-uniform `τ`-critical hypergraph with transversal number `t` has at most
`(t + 2).choose 2` vertices.
-/

@[expose] public section

namespace SP

open Finset

variable {α : Type*} [DecidableEq α]

/-- The graph whose edges are the members of a finite set of pairs. -/
def pairGraph (E : Finset (Finset α)) : SimpleGraph (E.biUnion id) where
  Adj u v := u ≠ v ∧ ({u.1, v.1} : Finset α) ∈ E
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma pairGraph_adj {E : Finset (Finset α)} {u v : E.biUnion id} :
    (pairGraph E).Adj u v ↔ u ≠ v ∧ ({u.1, v.1} : Finset α) ∈ E := Iff.rfl

lemma pairGraph_prop {E : Finset (Finset α)} {T : ℕ}
    (h : ∀ e ∈ E, ∃ B : Finset α, Disjoint B e ∧ #B + 1 ≤ T ∧ ∀ f ∈ E, f ≠ e → ∃ x ∈ f, x ∈ B) :
    PropPi (pairGraph E) T := by
  classical
  intro x y hxy
  obtain ⟨B, hBe, hBc, hB⟩ := h _ hxy.2
  rw [disjoint_right] at hBe
  refine ⟨univ.filter fun v : E.biUnion id => v.1 ∈ B, ?_, ?_, ?_, ?_⟩
  · intro hx; exact hBe (by simp) (mem_filter.1 hx).2
  · intro hy; exact hBe (by simp) (mem_filter.1 hy).2
  · refine (Nat.add_le_add_right ?_ 1).trans hBc
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro v hv
    exact (mem_filter.1 (mem_coe.1 hv)).2
  · intro u v huv hne
    have hne' : ({u.1, v.1} : Finset α) ≠ {x.1, y.1} := by
      intro he
      have hu : u.1 ∈ ({x.1, y.1} : Finset α) := he ▸ by simp
      have hv : v.1 ∈ ({x.1, y.1} : Finset α) := he ▸ by simp
      simp only [mem_insert, mem_singleton, ← Subtype.ext_iff] at hu hv
      apply hne
      have := huv.1
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl this
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl this
    obtain ⟨z, hz, hzB⟩ := hB _ huv.2 hne'
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Or.inl (mem_filter.2 ⟨mem_univ _, hzB⟩)
    · exact Or.inr (mem_filter.2 ⟨mem_univ _, hzB⟩)

lemma pairGraph_edges {E : Finset (Finset α)} (hE : ∀ e ∈ E, #e = 2) :
    #E ≤ (pairGraph E).edgeSet.ncard := by
  let ψ : Sym2 (E.biUnion id) → Finset α :=
    Sym2.lift ⟨fun a b => {a.1, b.1}, fun a b => pair_comm _ _⟩
  have hsub : (E : Set (Finset α)) ⊆ ψ '' (pairGraph E).edgeSet := by
    intro e he
    have he := mem_coe.1 he
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (hE e he)
    refine ⟨s(⟨a, mem_biUnion.2 ⟨_, he, by simp⟩⟩, ⟨b, mem_biUnion.2 ⟨_, he, by simp⟩⟩), ?_, rfl⟩
    rw [SimpleGraph.mem_edgeSet]
    exact ⟨fun h => hab (Subtype.ext_iff.1 h), he⟩
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))

lemma pairGraph_support {E : Finset (Finset α)} (hE : ∀ e ∈ E, #e = 2) :
    (pairGraph E).support = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  rintro ⟨v, hv⟩
  obtain ⟨e, he, hve⟩ := mem_biUnion.1 hv
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (hE e he)
  have ha : a ∈ E.biUnion id := mem_biUnion.2 ⟨_, he, by simp⟩
  have hb : b ∈ E.biUnion id := mem_biUnion.2 ⟨_, he, by simp⟩
  rw [SimpleGraph.mem_support]
  simp only [id, mem_insert, mem_singleton] at hve
  rcases hve with rfl | rfl
  · exact ⟨⟨b, hb⟩, fun h => hab (Subtype.ext_iff.1 h), he⟩
  · refine ⟨⟨a, ha⟩, fun h => hab (Subtype.ext_iff.1 h).symm, ?_⟩
    rw [pair_comm]; exact he

lemma pairGraph_card {E : Finset (Finset α)} (hE : ∀ e ∈ E, #e = 2) :
    (pairGraph E).support.ncard = #(E.biUnion id) := by
  rw [pairGraph_support hE, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The graph bound for a graph given as a finite set of pairs. -/
theorem graph_bound_finset (E : Finset (Finset α)) (hE : ∀ e ∈ E, #e = 2) (T : ℕ)
    (h : ∀ e ∈ E, ∃ B : Finset α, Disjoint B e ∧ #B + 1 ≤ T ∧ ∀ f ∈ E, f ≠ e → ∃ x ∈ f, x ∈ B) :
    #E + #(E.biUnion id) ≤ (T + 2).choose 2 := by
  have hb := graph_bound (pairGraph E) T (pairGraph_prop h)
  have h1 := pairGraph_edges hE
  have h2 := pairGraph_card hE
  omega

/-- A set that meets all triples of a four-element set has two elements in it. -/
lemma two_le_inter {S K : Finset α} (hK : #K = 4) (h : ∀ e ⊆ K, #e = 3 → ∃ x ∈ e, x ∈ S) :
    2 ≤ #(S ∩ K) := by
  by_contra hlt
  have h1 : #(K \ S) + #(S ∩ K) = #K := by rw [inter_comm]; exact card_sdiff_add_card_inter K S
  obtain ⟨e, he, hcard⟩ := exists_subset_card_eq (s := K \ S) (n := 3) (by omega)
  obtain ⟨x, hx, hxS⟩ := h e (he.trans sdiff_subset) hcard
  exact (mem_sdiff.1 (he hx)).2 hxS

/-- Counting the elements of a set in `U` and in disjoint four-element sets. -/
lemma count_inter {S U : Finset α} {𝒦 : Finset (Finset α)} (hK : ∀ K ∈ 𝒦, #K = 4)
    (hd : ∀ K ∈ 𝒦, ∀ K' ∈ 𝒦, K ≠ K' → Disjoint K K') (hU : ∀ K ∈ 𝒦, Disjoint K U)
    (h : ∀ K ∈ 𝒦, ∀ e ⊆ K, #e = 3 → ∃ x ∈ e, x ∈ S) : #(S ∩ U) + 2 * #𝒦 ≤ #S := by
  have h1 : #(𝒦.biUnion fun K => S ∩ K) = ∑ K ∈ 𝒦, #(S ∩ K) := by
    refine card_biUnion fun K hK K' hK' hne => ?_
    exact (hd K hK K' hK' hne).mono inter_subset_right inter_subset_right
  have h2 : #𝒦 • 2 ≤ ∑ K ∈ 𝒦, #(S ∩ K) :=
    card_nsmul_le_sum _ _ _ fun K hK' => two_le_inter (hK K hK') (h K hK')
  have h3 : Disjoint (S ∩ U) (𝒦.biUnion fun K => S ∩ K) := by
    rw [disjoint_biUnion_right]
    exact fun K hK' => (hU K hK').symm.mono inter_subset_right inter_subset_right
  have h4 : (S ∩ U) ∪ (𝒦.biUnion fun K => S ∩ K) ⊆ S :=
    union_subset inter_subset_left (biUnion_subset.2 fun K _ => inter_subset_left)
  have h5 := card_le_card h4
  rw [card_union_of_disjoint h3, h1] at h5
  rw [smul_eq_mul] at h2
  omega

lemma choose_step (s u : ℕ) : 4 * u + (s + 2).choose 2 ≤ (s + 2 * u + 2).choose 2 := by
  have h1 := choose_two_mul s
  have h2 := choose_two_mul (s + 2 * u)
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp
  · nlinarith [Nat.mul_le_mul hu hu, Nat.zero_le (s * u)]

/-- The pair that remains of the triple `f` when its private vertex `y f` is deleted. -/
def pairOf (y : Finset α → α) (f : Finset α) : Finset α := f.erase (y f)

/-- The vertices of `F` are the vertices and, at most, the edges of the graph of pairs. -/
lemma linear_part_card {F F₀ : Finset (Finset α)} {y : Finset α → α}
    (hU : F₀.biUnion id = F.biUnion id) (hinj : Set.InjOn (pairOf y) F₀) :
    #(F.biUnion id) ≤ #(F₀.image (pairOf y)) +
      #((F₀.image (pairOf y)).biUnion id) := by
  have hsub : F.biUnion id ⊆ (F₀.image (pairOf y)).biUnion id ∪ F₀.image y := by
    intro x hx
    rw [← hU] at hx
    obtain ⟨f, hf, hxf⟩ := mem_biUnion.1 hx
    by_cases hxy : x = y f
    · exact mem_union_right _ (hxy ▸ mem_image_of_mem _ hf)
    · exact mem_union_left _
        (mem_biUnion.2 ⟨_, mem_image_of_mem _ hf, mem_erase.2 ⟨hxy, hxf⟩⟩)
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 : #(F₀.image y) ≤ #F₀ := card_image_le
  rw [card_image_of_injOn hinj]
  omega

/-- A minimal subfamily `F₀` of the linear part with the same vertices. Every member `f` has a private
vertex `y f`, and the pairs `pairOf y f` satisfy the hypothesis of the graph bound. -/
lemma linear_part_pairs [Nonempty α] {H F 𝒦 : Finset (Finset α)} (h3 : ∀ e ∈ H, #e = 3) {t : ℕ}
    (hc : Critical H t) (hFH : F ⊆ H) (hFl : Linear F)
    (hK : ∀ K ∈ 𝒦, #K = 4 ∧ ∀ e ⊆ K, #e = 3 → e ∈ H)
    (hKd : ∀ K ∈ 𝒦, ∀ K' ∈ 𝒦, K ≠ K' → Disjoint K K')
    (hKF : ∀ K ∈ 𝒦, ∀ f ∈ F, Disjoint K f) :
    ∃ (F₀ : Finset (Finset α)) (y : Finset α → α), F₀ ⊆ F ∧ F₀.biUnion id = F.biUnion id ∧
      (∀ f ∈ F₀, y f ∈ f) ∧ (∀ f ∈ F₀, ∀ g ∈ F₀, y f ∈ g → g = f) ∧
      Set.InjOn (pairOf y) F₀ ∧ (∀ f ∈ F₀, #(pairOf y f) = 2) ∧
      ∀ e ∈ F₀.image (pairOf y), ∃ B : Finset α, Disjoint B e ∧
        #B + 1 ≤ t - 2 * #𝒦 ∧
        ∀ f ∈ F₀.image (pairOf y), f ≠ e → ∃ x ∈ f, x ∈ B := by
  classical
  obtain ⟨U, hU⟩ : ∃ U, U = F.biUnion id := ⟨_, rfl⟩
  rw [← hU]
  have hKU : ∀ K ∈ 𝒦, Disjoint K U := by
    intro K hK'
    rw [hU, disjoint_biUnion_right]
    exact fun f hf => hKF K hK' f hf
  -- a minimal subfamily with the same union
  obtain ⟨F₀, hF₀, hmin⟩ := exists_min_image (F.powerset.filter fun F' => F'.biUnion id = U)
    (fun F' => #F') ⟨F, mem_filter.2 ⟨mem_powerset.2 Subset.rfl, hU.symm⟩⟩
  obtain ⟨hF₀F, hF₀U⟩ := mem_filter.1 hF₀
  have hF₀F := mem_powerset.1 hF₀F
  -- private vertices
  have hpriv : ∀ f, f ∈ F₀ → ∃ y, y ∈ f ∧ ∀ g ∈ F₀, y ∈ g → g = f := by
    intro f hf
    by_contra hcon
    push Not at hcon
    have hcov : (F₀.erase f).biUnion id = U := by
      rw [← hF₀U]
      refine Subset.antisymm (biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _)) ?_
      intro x hx
      obtain ⟨g, hg, hxg⟩ := mem_biUnion.1 hx
      by_cases hgf : g = f
      · obtain ⟨g', hg', hxg', hne⟩ := hcon x (hgf ▸ hxg)
        exact mem_biUnion.2 ⟨g', mem_erase.2 ⟨hne, hg'⟩, hxg'⟩
      · exact mem_biUnion.2 ⟨g, mem_erase.2 ⟨hgf, hg⟩, hxg⟩
    have h1 := hmin (F₀.erase f)
      (mem_filter.2 ⟨mem_powerset.2 ((erase_subset _ _).trans hF₀F), hcov⟩)
    have h2 := card_erase_add_one hf
    omega
  choose! y hyf hyu using hpriv
  -- the pairs
  let A : Finset α → Finset α := pairOf y
  have hAcard : ∀ f ∈ F₀, #(A f) = 2 := by
    intro f hf
    change #(f.erase (y f)) = 2
    rw [card_erase_of_mem (hyf f hf), h3 f (hFH (hF₀F hf))]
  have hAsub : ∀ f ∈ F₀, ∀ g ∈ F₀, A g ⊆ A f → g = f := by
    intro f hf g hg hsub
    by_contra hne
    have h1 := hFl g (hF₀F hg) f (hF₀F hf) hne
    have h2 : A g ⊆ g ∩ f :=
      subset_inter (erase_subset _ _) (hsub.trans (erase_subset _ _))
    have h4 := card_le_card h2
    rw [hAcard g hg] at h4
    omega
  have hinj : Set.InjOn A F₀ := by
    intro f hf g hg hfg
    exact hAsub g (mem_coe.1 hg) f (mem_coe.1 hf) (le_of_eq hfg)
  refine ⟨F₀, y, hF₀F, hF₀U, hyf, hyu, hinj, hAcard, ?_⟩
  · intro e he
    obtain ⟨f, hf, rfl⟩ := mem_image.1 he
    obtain ⟨S, hSc, hSf, hSm⟩ := hc.exists_miss (hFH (hF₀F hf))
    rw [disjoint_left] at hSf
    have hcount : #(S ∩ U) + 2 * #𝒦 ≤ #S := by
      refine count_inter (fun K hK' => (hK K hK').1) hKd hKU fun K hK' d hd hdcard => ?_
      refine hSm d ((hK K hK').2 d hd hdcard) fun hdf => ?_
      obtain ⟨x, hx⟩ : d.Nonempty := card_pos.1 (by omega)
      exact disjoint_left.1 (hKF K hK' f (hF₀F hf)) (hd hx) (hdf ▸ hx)
    -- replace every private vertex by a vertex of its pair
    have hφ : ∀ x, ∃ z, (∀ g ∈ F₀, x = y g → g ≠ f → z ∈ A g ∧ z ∉ A f) ∧
        ((∀ g ∈ F₀, x ≠ y g) → z = x) := by
      intro x
      by_cases hx : ∃ g ∈ F₀, x = y g ∧ g ≠ f
      · obtain ⟨g, hg, hxg, hgf⟩ := hx
        have : ∃ z ∈ A g, z ∉ A f := by
          by_contra hcon
          push Not at hcon
          exact hgf (hAsub f hf g hg hcon)
        obtain ⟨z, hz, hz'⟩ := this
        refine ⟨z, fun g' hg' hxg' _ => ?_, fun h => absurd hxg (h g hg)⟩
        have : g = g' := hyu g' hg' g hg (hxg' ▸ hxg ▸ hyf g hg)
        exact this ▸ ⟨hz, hz'⟩
      · push Not at hx
        exact ⟨x, fun g hg hxg hgf => absurd (hx g hg hxg) hgf, fun _ => rfl⟩
    choose φ hφ1 hφ2 using hφ
    refine ⟨(S ∩ U).image φ, ?_, ?_, ?_⟩
    · rw [disjoint_left]
      intro z hz hzA
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      have hxS := (mem_inter.1 hx).1
      by_cases hxp : ∃ g ∈ F₀, x = y g
      · obtain ⟨g, hg, hxg⟩ := hxp
        refine (hφ1 x g hg hxg ?_).2 hzA
        rintro rfl
        exact hSf hxS (hxg ▸ hyf g hg)
      · push Not at hxp
        rw [hφ2 x hxp] at hzA
        exact hSf hxS (mem_of_mem_erase hzA)
    · have : #((S ∩ U).image φ) ≤ #(S ∩ U) := card_image_le
      omega
    · intro e' he' hne
      obtain ⟨g, hg, rfl⟩ := mem_image.1 he'
      have hgf : g ≠ f := fun h => hne (h ▸ rfl)
      obtain ⟨x, hxg, hxS⟩ := hSm g (hFH (hF₀F hg)) hgf
      have hxU : x ∈ U := by
        rw [← hF₀U]; exact mem_biUnion.2 ⟨g, hg, hxg⟩
      refine ⟨φ x, ?_, mem_image_of_mem _ (mem_inter.2 ⟨hxS, hxU⟩)⟩
      by_cases hxp : ∃ g' ∈ F₀, x = y g'
      · obtain ⟨g', hg', hxg'⟩ := hxp
        have : g = g' := hyu g' hg' g hg (hxg' ▸ hxg)
        exact (hφ1 x g hg (this ▸ hxg') hgf).1
      · push Not at hxp
        rw [hφ2 x hxp]
        exact mem_erase.2 ⟨hxp g hg, hxg⟩

/-- The number of vertices of the linear part. -/
lemma linear_part_bound {H F 𝒦 : Finset (Finset α)} (h3 : ∀ e ∈ H, #e = 3) {t : ℕ}
    (hc : Critical H t) (hFH : F ⊆ H) (hFl : Linear F)
    (hK : ∀ K ∈ 𝒦, #K = 4 ∧ ∀ e ⊆ K, #e = 3 → e ∈ H)
    (hKd : ∀ K ∈ 𝒦, ∀ K' ∈ 𝒦, K ≠ K' → Disjoint K K')
    (hKF : ∀ K ∈ 𝒦, ∀ f ∈ F, Disjoint K f) :
    #(F.biUnion id) ≤ (t - 2 * #𝒦 + 2).choose 2 := by
  rcases isEmpty_or_nonempty α with hα | hα
  · rw [Finset.eq_empty_of_isEmpty (F.biUnion id), card_empty]; exact Nat.zero_le _
  obtain ⟨F₀, y, -, hF₀U, -, -, hinj, hAcard, hprop⟩ :=
    linear_part_pairs h3 hc hFH hFl hK hKd hKF
  have hE := graph_bound_finset (F₀.image (pairOf y)) (by
    intro e he
    obtain ⟨f, hf, rfl⟩ := mem_image.1 he
    exact hAcard f hf) (t - 2 * #𝒦) hprop
  exact (linear_part_card hF₀U hinj).trans hE

/-- **Main theorem.** A `3`-uniform `τ`-critical hypergraph `H` with `τ(H) = t` has at most
`(t + 2).choose 2` vertices (the vertices are the elements of the edges). -/
theorem main {H : Finset (Finset α)} (h3 : ∀ e ∈ H, #e = 3) {t : ℕ} (hc : Critical H t) :
    #(H.biUnion id) ≤ (t + 2).choose 2 := by
  obtain ⟨F, 𝒦, hFH, hFl, hK, hKd, hKF, hV⟩ := decomposition h3 hc
  have hb := linear_part_bound h3 hc hFH hFl hK hKd hKF
  obtain ⟨S, hS, hSt⟩ := hc.1.1
  have h2u : #(S ∩ F.biUnion id) + 2 * #𝒦 ≤ #S := by
    refine count_inter (fun K hK' => (hK K hK').1) hKd ?_
      fun K hK' e he hecard => hS e ((hK K hK').2 e he hecard)
    intro K hK'
    rw [disjoint_biUnion_right]
    exact fun f hf => hKF K hK' f hf
  have h4 : #(𝒦.biUnion id) ≤ #𝒦 * 4 :=
    card_biUnion_le_card_mul _ _ _ fun K hK' => ((hK K hK').1).le
  have h5 := choose_step (t - 2 * #𝒦) #𝒦
  have h6 : t - 2 * #𝒦 + 2 * #𝒦 + 2 = t + 2 := by omega
  rw [h6] at h5
  rw [hV]
  have h7 := card_union_le (F.biUnion id) (𝒦.biUnion id)
  omega

end SP
