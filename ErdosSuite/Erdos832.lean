module

public import Mathlib

@[expose] public section

namespace Finset

/-- Every edge has exactly `r` vertices. -/
def IsUniform {V : Type*} (H : Finset (Finset V)) (r : ℕ) : Prop :=
  ∀ e ∈ H, e.card = r

/-- A weak proper coloring has no monochromatic edge. -/
def IsProperHypergraphColoring {V : Type*} (H : Finset (Finset V)) {C : Type*} (c : V → C) : Prop :=
  ∀ e ∈ H, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y

/-- The edge family admits a weak proper coloring with `k` colors. -/
def HypergraphColorable {V : Type*} (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, H.IsProperHypergraphColoring c

/-- The weak chromatic number is exactly `k`. -/
def HasHypergraphChromaticNumber {V : Type*} (H : Finset (Finset V)) (k : ℕ) : Prop :=
  H.HypergraphColorable k ∧ ∀ j < k, ¬ H.HypergraphColorable j

end Finset

namespace Erdos832

open Filter Asymptotics

section Helpers

private lemma hypergraphColorable_mono {V : Type*} {H : Finset (Finset V)} {j k : ℕ}
    (hjk : j ≤ k) (hc : H.HypergraphColorable j) : H.HypergraphColorable k := by
  rcases hc with ⟨c, hc⟩
  refine ⟨fun v => Fin.castLE hjk (c v), ?_⟩
  intro e he
  rcases hc e he with ⟨x, hx, y, hy, hxy⟩
  exact ⟨x, hx, y, hy, fun h => hxy (Fin.castLE_injective hjk h)⟩

private lemma hypergraphColorable_empty {V : Type*} {k : ℕ} (hk : 1 ≤ k) :
    (∅ : Finset (Finset V)).HypergraphColorable k := by
  refine ⟨fun _ => ⟨0, hk⟩, ?_⟩
  intro e he
  simp at he

/-- Any non-`(k - 1)`-colorable `r`-uniform hypergraph (`r ≥ 2`, `k ≥ 2`) contains a
subhypergraph with exact chromatic number `k`. -/
private lemma exists_critical_subhypergraph {V : Type*} [DecidableEq V]
    {H : Finset (Finset V)} {r k : ℕ}
    (hr : 2 ≤ r) (hk : 2 ≤ k) (hunif : H.IsUniform r)
    (hnot : ¬ H.HypergraphColorable (k - 1)) :
    ∃ H' ⊆ H, H'.IsUniform r ∧ H'.HasHypergraphChromaticNumber k ∧ H'.card ≤ H.card := by
  classical
  let P : ℕ → Prop := fun m =>
    ∃ H' ⊆ H, H'.card = m ∧ ¬ H'.HypergraphColorable (k - 1)
  have hex : ∃ m, P m := ⟨H.card, H, Finset.Subset.rfl, rfl, hnot⟩
  obtain ⟨H', hH'sub, hH'card, hH'not⟩ := Nat.find_spec hex
  have hH'unif : H'.IsUniform r := fun e he => hunif e (hH'sub he)
  have hH'ne : H'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp] at hH'not
    exact hH'not (hypergraphColorable_empty (by omega))
  obtain ⟨e₀, he₀⟩ := hH'ne
  have herase_card : (H'.erase e₀).card < Nat.find hex := by
    rw [← hH'card]
    exact Finset.card_erase_lt_of_mem he₀
  have herase_col : (H'.erase e₀).HypergraphColorable (k - 1) := by
    by_contra hnot'
    exact Nat.find_min hex herase_card
      ⟨H'.erase e₀, (Finset.erase_subset e₀ H').trans hH'sub, rfl, hnot'⟩
  obtain ⟨c, hc⟩ := herase_col
  have he₀_card : e₀.card = r := hH'unif e₀ he₀
  have he₀_ne : e₀.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v₀, hv₀⟩ := he₀_ne
  let lastColor : Fin k := ⟨k - 1, by omega⟩
  let c' : V → Fin k := fun v =>
    if v = v₀ then lastColor else Fin.castLE (by omega : k - 1 ≤ k) (c v)
  have hc'_proper : H'.IsProperHypergraphColoring c' := by
    intro e he
    by_cases hv : v₀ ∈ e
    · have he_card : 2 ≤ e.card := by rw [hH'unif e he]; omega
      have hne : (e.erase v₀).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hv]
        omega
      obtain ⟨v₁, hv₁⟩ := hne
      have hv₁_ne : v₁ ≠ v₀ := (Finset.mem_erase.mp hv₁).1
      have hv₁_mem : v₁ ∈ e := (Finset.mem_erase.mp hv₁).2
      refine ⟨v₀, hv, v₁, hv₁_mem, ?_⟩
      simp only [c', ↓reduceIte, hv₁_ne]
      intro hEq
      have hval := congrArg Fin.val hEq
      simp only [lastColor, Fin.val_castLE] at hval
      have := (c v₁).isLt
      omega
    · have he_ne : e ≠ e₀ := fun h => hv (h ▸ hv₀)
      obtain ⟨x, hx, y, hy, hxy⟩ := hc e (Finset.mem_erase.mpr ⟨he_ne, he⟩)
      have hx_ne : x ≠ v₀ := fun h => hv (h ▸ hx)
      have hy_ne : y ≠ v₀ := fun h => hv (h ▸ hy)
      refine ⟨x, hx, y, hy, ?_⟩
      simp only [c', hx_ne, hy_ne, ↓reduceIte]
      intro hEq
      exact hxy (Fin.castLE_injective (by omega : k - 1 ≤ k) hEq)
  refine ⟨H', hH'sub, hH'unif, ⟨⟨c', hc'_proper⟩, ?_⟩, Finset.card_le_card hH'sub⟩
  intro j hj hcol
  exact hH'not (hypergraphColorable_mono (by omega) hcol)

private lemma transport_hypergraph {V W : Type*} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (H : Finset (Finset V)) {r k : ℕ}
    (hunif : H.IsUniform r) (hchr : H.HasHypergraphChromaticNumber k) :
    ∃ H' : Finset (Finset W),
      H'.IsUniform r ∧ H'.HasHypergraphChromaticNumber k ∧ H'.card = H.card := by
  let emb : Finset V ↪ Finset W := (Finset.mapEmbedding e.toEmbedding).toEmbedding
  refine ⟨H.map emb, ?_, ?_, Finset.card_map emb⟩
  · intro f hf
    rcases Finset.mem_map.mp hf with ⟨g, hg, rfl⟩
    change (g.map e.toEmbedding).card = r
    rw [Finset.card_map]
    exact hunif g hg
  · have hiff : ∀ j : ℕ, (H.map emb).HypergraphColorable j ↔ H.HypergraphColorable j := by
      intro j
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨fun v => c (e v), ?_⟩
        intro g hg
        rcases hc (emb g) (Finset.mem_map_of_mem emb hg) with ⟨x, hx, y, hy, hxy⟩
        change x ∈ g.map e.toEmbedding at hx
        change y ∈ g.map e.toEmbedding at hy
        rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
        rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
        exact ⟨x', hx', y', hy', hxy⟩
      · rintro ⟨c, hc⟩
        refine ⟨fun w => c (e.symm w), ?_⟩
        intro f hf
        rcases Finset.mem_map.mp hf with ⟨g, hg, rfl⟩
        rcases hc g hg with ⟨x, hx, y, hy, hxy⟩
        refine ⟨e x, ?_, e y, ?_, ?_⟩
        · change e x ∈ g.map e.toEmbedding
          exact Finset.mem_map_of_mem e.toEmbedding hx
        · change e y ∈ g.map e.toEmbedding
          exact Finset.mem_map_of_mem e.toEmbedding hy
        · simpa using hxy
    exact ⟨(hiff k).mpr hchr.1, fun j hj h => hchr.2 j hj ((hiff j).mp h)⟩

private def inlEmb (m m' : ℕ) : Fin m ↪ Fin m ⊕ Fin m' :=
  ⟨Sum.inl, Sum.inl_injective⟩

private def inrEmb (m m' : ℕ) : Fin m' ↪ Fin m ⊕ Fin m' :=
  ⟨Sum.inr, Sum.inr_injective⟩

private def pairEdge {m m' : ℕ} (p : Finset (Fin m) × Finset (Fin m')) :
    Finset (Fin m ⊕ Fin m') :=
  p.1.map (inlEmb m m') ∪ p.2.map (inrEmb m m')

private lemma pairEdge_injective {m m' : ℕ} :
    Function.Injective (@pairEdge m m') := by
  rintro ⟨S₁, T₁⟩ ⟨S₂, T₂⟩ h
  have h1 : S₁ = S₂ := by
    ext a
    have hm : Sum.inl a ∈ pairEdge (S₁, T₁) ↔ Sum.inl a ∈ pairEdge (S₂, T₂) := by rw [h]
    simpa [pairEdge, inlEmb, inrEmb] using hm
  have h2 : T₁ = T₂ := by
    ext b
    have hm : Sum.inr b ∈ pairEdge (S₁, T₁) ↔ Sum.inr b ∈ pairEdge (S₂, T₂) := by rw [h]
    simpa [pairEdge, inlEmb, inrEmb] using hm
  exact Prod.ext h1 h2

private def E40 (m m' : ℕ) : Finset (Finset (Fin m ⊕ Fin m')) :=
  ((Finset.univ : Finset (Fin m)).powersetCard 4).map
    (Finset.mapEmbedding (inlEmb m m')).toEmbedding

private def E04 (m m' : ℕ) : Finset (Finset (Fin m ⊕ Fin m')) :=
  ((Finset.univ : Finset (Fin m')).powersetCard 4).map
    (Finset.mapEmbedding (inrEmb m m')).toEmbedding

private def E22 {m m' : ℕ} (M : Fin m → Fin m' → ZMod 2) : Finset (Finset (Fin m ⊕ Fin m')) :=
  (((Finset.univ : Finset (Fin m)).powersetCard 2 ×ˢ
      (Finset.univ : Finset (Fin m')).powersetCard 2).filter
    (fun p => ∑ a ∈ p.1, ∑ b ∈ p.2, M a b = 0)).map ⟨pairEdge, pairEdge_injective⟩

private def giraudH {m m' : ℕ} (M : Fin m → Fin m' → ZMod 2) : Finset (Finset (Fin m ⊕ Fin m')) :=
  E40 m m' ∪ E04 m m' ∪ E22 M

private lemma giraudH_isUniform {m m' : ℕ} (M : Fin m → Fin m' → ZMod 2) :
    (giraudH M).IsUniform 4 := by
  intro e he
  simp only [giraudH, Finset.mem_union] at he
  rcases he with (he | he) | he
  · rcases Finset.mem_map.mp he with ⟨S, hS, rfl⟩
    change (S.map (inlEmb m m')).card = 4
    rw [Finset.card_map]
    exact (Finset.mem_powersetCard.mp hS).2
  · rcases Finset.mem_map.mp he with ⟨T, hT, rfl⟩
    change (T.map (inrEmb m m')).card = 4
    rw [Finset.card_map]
    exact (Finset.mem_powersetCard.mp hT).2
  · rcases Finset.mem_map.mp he with ⟨⟨S, T⟩, hST, rfl⟩
    have hST' := (Finset.mem_filter.mp hST).1
    have hS : S.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hST').1).2
    have hT : T.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hST').2).2
    have hdisj : Disjoint (S.map (inlEmb m m')) (T.map (inrEmb m m')) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨a, _, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨b, _, hb⟩
      simp [inlEmb, inrEmb] at hb
    change (S.map (inlEmb m m') ∪ T.map (inrEmb m m')).card = 4
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, hS, hT]

private lemma giraudH_card_le {m m' : ℕ} (M : Fin m → Fin m' → ZMod 2) :
    (giraudH M).card ≤ m.choose 4 + m'.choose 4 + (E22 M).card := by
  have h1 : (E40 m m').card = m.choose 4 := by
    simp [E40]
  have h2 : (E04 m m').card = m'.choose 4 := by
    simp [E04]
  calc
    (giraudH M).card = (E40 m m' ∪ E04 m m' ∪ E22 M).card := rfl
    _ ≤ (E40 m m' ∪ E04 m m').card + (E22 M).card := Finset.card_union_le _ _
    _ ≤ (E40 m m').card + (E04 m m').card + (E22 M).card := by
      linarith [Finset.card_union_le (E40 m m') (E04 m m')]
    _ = m.choose 4 + m'.choose 4 + (E22 M).card := by rw [h1, h2]

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma zmod2_add_one_add_one (x : ZMod 2) : x + 1 + 1 = x := by
  fin_cases x <;> rfl

private lemma card_matrices_sum_zero {m m' : ℕ}
    (S : Finset (Fin m)) (T : Finset (Fin m')) (hS : S.Nonempty) (hT : T.Nonempty) :
    2 * (Finset.univ.filter (fun M : Fin m → Fin m' → ZMod 2 =>
        ∑ a ∈ S, ∑ b ∈ T, M a b = 0)).card =
      Fintype.card (Fin m → Fin m' → ZMod 2) := by
  obtain ⟨a₀, ha₀⟩ := hS
  obtain ⟨b₀, hb₀⟩ := hT
  let flip : (Fin m → Fin m' → ZMod 2) → (Fin m → Fin m' → ZMod 2) :=
    fun M => Function.update M a₀ (Function.update (M a₀) b₀ (M a₀ b₀ + 1))
  have hflip_inv : Function.Involutive flip := by
    intro M
    ext a b
    by_cases ha : a = a₀
    · subst ha
      by_cases hb : b = b₀
      · subst hb
        simp [flip, zmod2_add_one_add_one]
      · simp [flip, hb]
    · simp [flip, ha]
  have hflip_sum : ∀ M, ∑ a ∈ S, ∑ b ∈ T, flip M a b = (∑ a ∈ S, ∑ b ∈ T, M a b) + 1 := by
    intro M
    have hinner : ∀ a ∈ S, ∑ b ∈ T, flip M a b =
        (∑ b ∈ T, M a b) + (if a = a₀ then (1 : ZMod 2) else 0) := by
      intro a _
      by_cases ha : a = a₀
      · rw [ha]
        simp only [↓reduceIte]
        rw [← Finset.add_sum_erase _ _ hb₀, ← Finset.add_sum_erase _ _ hb₀]
        have hrest : ∑ b ∈ T.erase b₀, flip M a₀ b = ∑ b ∈ T.erase b₀, M a₀ b := by
          refine Finset.sum_congr rfl ?_
          intro b hb
          have hb_ne : b ≠ b₀ := (Finset.mem_erase.mp hb).1
          simp [flip, hb_ne]
        rw [hrest]
        simp only [flip, Function.update_self]
        ring
      · simp only [ha, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl ?_
        intro b _
        simp [flip, ha]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_ite_eq' S a₀]
    simp [ha₀]
  let A := Finset.univ.filter (fun M : Fin m → Fin m' → ZMod 2 => ∑ a ∈ S, ∑ b ∈ T, M a b = 0)
  let B := Finset.univ.filter (fun M : Fin m → Fin m' → ZMod 2 => ∑ a ∈ S, ∑ b ∈ T, M a b ≠ 0)
  have hAB_card : A.card = B.card := by
    refine Finset.card_bij (fun M _ => flip M) ?_ ?_ ?_
    · intro M hM
      have h0 : ∑ a ∈ S, ∑ b ∈ T, M a b = 0 := (Finset.mem_filter.mp hM).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hflip_sum M, h0, zero_add]
      decide
    · intro M₁ _ M₂ _ hEq
      have := congrArg flip hEq
      simpa [hflip_inv M₁, hflip_inv M₂] using this
    · intro M hM
      have hne : ∑ a ∈ S, ∑ b ∈ T, M a b ≠ 0 := (Finset.mem_filter.mp hM).2
      refine ⟨flip M, ?_, hflip_inv M⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hflip_sum M]
      generalize ∑ a ∈ S, ∑ b ∈ T, M a b = s at hne ⊢
      fin_cases s
      · exact (hne rfl).elim
      · decide
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro M hMA hMB
    exact (Finset.mem_filter.mp hMB).2 (Finset.mem_filter.mp hMA).2
  have hunion : A ∪ B = Finset.univ := by
    ext M
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em _
  have hsum : A.card + B.card = Fintype.card (Fin m → Fin m' → ZMod 2) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  change 2 * A.card = Fintype.card (Fin m → Fin m' → ZMod 2)
  omega

private lemma exists_good_matrix (m m' : ℕ) :
    ∃ M : Fin m → Fin m' → ZMod 2, 2 * (E22 M).card ≤ m.choose 2 * m'.choose 2 := by
  let P := (Finset.univ : Finset (Fin m)).powersetCard 2 ×ˢ
    (Finset.univ : Finset (Fin m')).powersetCard 2
  have hP_card : P.card = m.choose 2 * m'.choose 2 := by
    simp [P]
  have hsum : 2 * ∑ M : Fin m → Fin m' → ZMod 2, (E22 M).card =
      (m.choose 2 * m'.choose 2) * Fintype.card (Fin m → Fin m' → ZMod 2) := by
    have hE22 : ∀ M : Fin m → Fin m' → ZMod 2,
        (E22 M).card = ∑ p ∈ P, if ∑ a ∈ p.1, ∑ b ∈ p.2, M a b = 0 then 1 else 0 := by
      intro M
      rw [E22, Finset.card_map, Finset.card_filter]
    simp_rw [hE22]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ p ∈ P,
        2 * ∑ M : Fin m → Fin m' → ZMod 2, (if ∑ a ∈ p.1, ∑ b ∈ p.2, M a b = 0 then 1 else 0) =
          Fintype.card (Fin m → Fin m' → ZMod 2) := by
      intro p hp
      have hp1 : p.1.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2
      have hp2 : p.2.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2).2
      rw [← Finset.card_filter]
      exact card_matrices_sum_zero p.1 p.2 (Finset.card_pos.mp (by omega))
        (Finset.card_pos.mp (by omega))
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hP_card]
  by_contra hall
  push Not at hall
  have hlt : (m.choose 2 * m'.choose 2) * Fintype.card (Fin m → Fin m' → ZMod 2) <
      ∑ M : Fin m → Fin m' → ZMod 2, 2 * (E22 M).card := by
    calc
      (m.choose 2 * m'.choose 2) * Fintype.card (Fin m → Fin m' → ZMod 2)
          = ∑ _M : Fin m → Fin m' → ZMod 2, (m.choose 2 * m'.choose 2) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ < ∑ M : Fin m → Fin m' → ZMod 2, 2 * (E22 M).card := by
            exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun M _ => hall M)
  rw [← Finset.mul_sum] at hlt
  omega

/-- Every 5-element subset of `Fin m ⊕ Fin m'` contains an edge of `giraudH M`. -/
private lemma giraudH_no_indep_five {m m' : ℕ} (M : Fin m → Fin m' → ZMod 2)
    (X : Finset (Fin m ⊕ Fin m')) (hX : 5 ≤ X.card) :
    ∃ e ∈ giraudH M, e ⊆ X := by
  let X₁ : Finset (Fin m) := Finset.univ.filter (fun a => Sum.inl a ∈ X)
  let X₂ : Finset (Fin m') := Finset.univ.filter (fun b => Sum.inr b ∈ X)
  have hXeq : X = X₁.map (inlEmb m m') ∪ X₂.map (inrEmb m m') := by
    ext x
    cases x with
    | inl a => simp [X₁, X₂, inlEmb, inrEmb]
    | inr b => simp [X₁, X₂, inlEmb, inrEmb]
  have hdisj : Disjoint (X₁.map (inlEmb m m')) (X₂.map (inrEmb m m')) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨b, _, hb⟩
    simp [inlEmb, inrEmb] at hb
  have hcard : X₁.card + X₂.card = X.card := by
    rw [hXeq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  by_cases h1 : 4 ≤ X₁.card
  · obtain ⟨S, hSX₁, hScard⟩ := Finset.exists_subset_card_eq h1
    refine ⟨S.map (inlEmb m m'), ?_, ?_⟩
    · simp only [giraudH, Finset.mem_union]
      left; left
      refine Finset.mem_map.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, rfl⟩
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
      exact (Finset.mem_filter.mp (hSX₁ ha)).2
  · by_cases h2 : 4 ≤ X₂.card
    · obtain ⟨T, hTX₂, hTcard⟩ := Finset.exists_subset_card_eq h2
      refine ⟨T.map (inrEmb m m'), ?_, ?_⟩
      · simp only [giraudH, Finset.mem_union]
        left; right
        refine Finset.mem_map.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩, rfl⟩
      · intro x hx
        rcases Finset.mem_map.mp hx with ⟨b, hb, rfl⟩
        exact (Finset.mem_filter.mp (hTX₂ hb)).2
    · by_cases h13 : 3 ≤ X₁.card
      · have h22 : 2 ≤ X₂.card := by omega
        obtain ⟨T, hTX₂, hTcard⟩ := Finset.exists_subset_card_eq h22
        let f : Fin m → ZMod 2 := fun a => ∑ b ∈ T, M a b
        have hlt : (Finset.univ : Finset (ZMod 2)).card < X₁.card := by
          simp only [Finset.card_univ, ZMod.card]
          omega
        obtain ⟨a₁, ha₁, a₂, ha₂, hne, hfeq⟩ :=
          Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := f) hlt (fun _ _ => Finset.mem_univ _)
        let S : Finset (Fin m) := {a₁, a₂}
        have hScard : S.card = 2 := Finset.card_pair hne
        have hsum0 : ∑ a ∈ S, ∑ b ∈ T, M a b = 0 := by
          simp only [S, Finset.sum_pair hne]
          change f a₁ + f a₂ = 0
          rw [hfeq]
          exact zmod2_add_self (f a₂)
        refine ⟨pairEdge (S, T), ?_, ?_⟩
        · simp only [giraudH, Finset.mem_union]
          right
          refine Finset.mem_map.mpr ⟨(S, T), ?_, rfl⟩
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
            Finset.mem_powersetCard]
          exact ⟨⟨⟨Finset.subset_univ S, hScard⟩, ⟨Finset.subset_univ T, hTcard⟩⟩, hsum0⟩
        · intro x hx
          simp only [pairEdge, Finset.mem_union] at hx
          rcases hx with hx | hx
          · rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
            have haX₁ : a ∈ X₁ := by
              simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with rfl | rfl <;> assumption
            exact (Finset.mem_filter.mp haX₁).2
          · rcases Finset.mem_map.mp hx with ⟨b, hb, rfl⟩
            exact (Finset.mem_filter.mp (hTX₂ hb)).2
      · have h12 : 2 ≤ X₁.card := by omega
        have h23 : 3 ≤ X₂.card := by omega
        obtain ⟨S, hSX₁, hScard⟩ := Finset.exists_subset_card_eq h12
        let g : Fin m' → ZMod 2 := fun b => ∑ a ∈ S, M a b
        have hlt : (Finset.univ : Finset (ZMod 2)).card < X₂.card := by
          simp only [Finset.card_univ, ZMod.card]
          omega
        obtain ⟨b₁, hb₁, b₂, hb₂, hne, hgeq⟩ :=
          Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := g) hlt (fun _ _ => Finset.mem_univ _)
        let T : Finset (Fin m') := {b₁, b₂}
        have hTcard : T.card = 2 := Finset.card_pair hne
        have hsum0 : ∑ a ∈ S, ∑ b ∈ T, M a b = 0 := by
          rw [Finset.sum_comm]
          simp only [T, Finset.sum_pair hne]
          change g b₁ + g b₂ = 0
          rw [hgeq]
          exact zmod2_add_self (g b₂)
        refine ⟨pairEdge (S, T), ?_, ?_⟩
        · simp only [giraudH, Finset.mem_union]
          right
          refine Finset.mem_map.mpr ⟨(S, T), ?_, rfl⟩
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
            Finset.mem_powersetCard]
          exact ⟨⟨⟨Finset.subset_univ S, hScard⟩, ⟨Finset.subset_univ T, hTcard⟩⟩, hsum0⟩
        · intro x hx
          simp only [pairEdge, Finset.mem_union] at hx
          rcases hx with hx | hx
          · rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
            exact (Finset.mem_filter.mp (hSX₁ ha)).2
          · rcases Finset.mem_map.mp hx with ⟨b, hb, rfl⟩
            have hbX₂ : b ∈ X₂ := by
              simp only [T, Finset.mem_insert, Finset.mem_singleton] at hb
              rcases hb with rfl | rfl <;> assumption
            exact (Finset.mem_filter.mp hbX₂).2

private lemma giraudH_not_colorable {t : ℕ} (M : Fin (2 * t) → Fin (2 * t + 1) → ZMod 2) :
    ¬ (giraudH M).HypergraphColorable t := by
  rintro ⟨c, hc⟩
  have hfiber : ∀ i : Fin t, (Finset.univ.filter (fun v => c v = i)).card ≤ 4 := by
    intro i
    by_contra hgt
    push Not at hgt
    obtain ⟨e, he, hesub⟩ := giraudH_no_indep_five M _ hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := hc e he
    have hcx : c x = i := (Finset.mem_filter.mp (hesub hx)).2
    have hcy : c y = i := (Finset.mem_filter.mp (hesub hy)).2
    exact hxy (hcx.trans hcy.symm)
  have hsum : (Finset.univ : Finset (Fin (2 * t) ⊕ Fin (2 * t + 1))).card =
      ∑ i : Fin t, (Finset.univ.filter (fun v => c v = i)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext v
      simp
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hvi hvj
      exact hij ((Finset.mem_filter.mp hvi).2.symm.trans (Finset.mem_filter.mp hvj).2)
  have hle : ∑ i : Fin t, (Finset.univ.filter (fun v => c v = i)).card ≤ 4 * t := by
    calc
      ∑ i : Fin t, (Finset.univ.filter (fun v => c v = i)).card
          ≤ ∑ _i : Fin t, 4 := Finset.sum_le_sum (fun i _ => hfiber i)
      _ = 4 * t := by simp [mul_comm]
  have htot : (Finset.univ : Finset (Fin (2 * t) ⊕ Fin (2 * t + 1))).card = 4 * t + 1 := by
    simp
    omega
  omega

private lemma choose_four_mul_24 (n : ℕ) :
    24 * n.choose 4 = n * (n - 1) * (n - 2) * (n - 3) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 4
  have h4 : Nat.factorial 4 = 24 := by decide
  rw [h4] at h
  rw [← h]
  simp [Nat.descFactorial_succ]
  ring

private lemma choose_two_mul_2 (n : ℕ) :
    2 * n.choose 2 = n * (n - 1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 2
  have h2 : Nat.factorial 2 = 2 := by decide
  rw [h2] at h
  rw [← h]
  simp [Nat.descFactorial_succ]
  ring

private lemma giraud_choose_lt {t : ℕ} (ht : 3 ≤ t) :
    2 * (2 * t).choose 4 + 2 * (2 * t + 1).choose 4 + (2 * t).choose 2 * (2 * t + 1).choose 2 <
      2 * (3 * t + 1).choose 4 := by
  suffices h : 24 * (2 * (2 * t).choose 4 + 2 * (2 * t + 1).choose 4 +
      (2 * t).choose 2 * (2 * t + 1).choose 2) < 24 * (2 * (3 * t + 1).choose 4) by
    omega
  have h1 : 24 * (2 * t).choose 4 = (2 * t) * (2 * t - 1) * (2 * t - 2) * (2 * t - 3) :=
    choose_four_mul_24 (2 * t)
  have h2 : 24 * (2 * t + 1).choose 4 = (2 * t + 1) * (2 * t) * (2 * t - 1) * (2 * t - 2) := by
    simpa [Nat.add_sub_cancel] using choose_four_mul_24 (2 * t + 1)
  have h3 : 24 * (3 * t + 1).choose 4 = (3 * t + 1) * (3 * t) * (3 * t - 1) * (3 * t - 2) := by
    simpa [Nat.add_sub_cancel] using choose_four_mul_24 (3 * t + 1)
  have h4 : 2 * (2 * t).choose 2 = (2 * t) * (2 * t - 1) := choose_two_mul_2 (2 * t)
  have h5 : 2 * (2 * t + 1).choose 2 = (2 * t + 1) * (2 * t) := by
    simpa [Nat.add_sub_cancel] using choose_two_mul_2 (2 * t + 1)
  have h6 : 24 * ((2 * t).choose 2 * (2 * t + 1).choose 2) =
      6 * ((2 * (2 * t).choose 2) * (2 * (2 * t + 1).choose 2)) := by ring
  have hL : 24 * (2 * (2 * t).choose 4 + 2 * (2 * t + 1).choose 4 +
      (2 * t).choose 2 * (2 * t + 1).choose 2) =
      2 * (24 * (2 * t).choose 4) + 2 * (24 * (2 * t + 1).choose 4) +
      24 * ((2 * t).choose 2 * (2 * t + 1).choose 2) := by ring
  have hR : 24 * (2 * (3 * t + 1).choose 4) = 2 * (24 * (3 * t + 1).choose 4) := by ring
  rw [hL, hR, h6, h1, h2, h3, h4, h5]
  zify [show 3 ≤ 2 * t by omega, show 2 ≤ 2 * t by omega, show 1 ≤ 2 * t by omega,
        show 2 ≤ 3 * t by omega, show 1 ≤ 3 * t by omega]
  have ht' : (3 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
  nlinarith [sq_nonneg ((t : ℤ) - 3), sq_nonneg ((t : ℤ) * (t : ℤ) - 9)]

end Helpers

/--
Let $r\geq 3$ and $k$ be sufficiently large in terms of $r$. Is it true that every $r$-uniform
hypergraph with chromatic number $k$ has at least
$$\binom{(r-1)(k-1)+1}{r}$$
edges, with equality only for the complete graph on $(r-1)(k-1)+1$ vertices?

This was disproved by Alon [Al85]. The validity of this conjecture for $r=3$ remains open.
-/
theorem erdos_832 :
    ¬ ∀ r : ℕ, 3 ≤ r → ∀ᶠ k : ℕ in atTop,
    ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
      H.IsUniform r → H.HasHypergraphChromaticNumber k →
      ((r - 1) * (k - 1) + 1).choose r ≤ H.card ∧
      (H.card = ((r - 1) * (k - 1) + 1).choose r →
        ∃ S : Finset (Fin n), S.card = (r - 1) * (k - 1) + 1 ∧ H = S.powersetCard r) := by
  intro h
  have h4 := h 4 (by omega)
  rw [Filter.eventually_atTop] at h4
  obtain ⟨K, hK⟩ := h4
  let k : ℕ := max K 4
  have hkK : K ≤ k := le_max_left K 4
  have hk4 : 4 ≤ k := le_max_right K 4
  let t : ℕ := k - 1
  have ht3 : 3 ≤ t := by omega
  obtain ⟨M, hM⟩ := exists_good_matrix (2 * t) (2 * t + 1)
  have hunif : (giraudH M).IsUniform 4 := giraudH_isUniform M
  have hnot : ¬ (giraudH M).HypergraphColorable (k - 1) := giraudH_not_colorable M
  obtain ⟨H', _, hH'unif, hH'chr, hH'card⟩ :=
    exists_critical_subhypergraph (by omega : 2 ≤ 4) (by omega : 2 ≤ k) hunif hnot
  obtain ⟨Hfin, hHfin_unif, hHfin_chr, hHfin_card⟩ :=
    transport_hypergraph finSumFinEquiv H' hH'unif hH'chr
  have hbound := (hK k hkK (2 * t + (2 * t + 1)) Hfin hHfin_unif hHfin_chr).1
  have hcard_le : Hfin.card ≤ (2 * t).choose 4 + (2 * t + 1).choose 4 + (E22 M).card := by
    calc
      Hfin.card = H'.card := hHfin_card
      _ ≤ (giraudH M).card := hH'card
      _ ≤ (2 * t).choose 4 + (2 * t + 1).choose 4 + (E22 M).card := giraudH_card_le M
  have hlt := giraud_choose_lt ht3
  have h3t : (4 - 1) * (k - 1) + 1 = 3 * t + 1 := by omega
  rw [h3t] at hbound
  omega

end Erdos832
